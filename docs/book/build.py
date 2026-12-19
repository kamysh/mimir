"""Build the Mimir reader and complete formal reference in one PDF."""

from collections import Counter
from pathlib import Path
import json
import re
import subprocess
import tempfile
import textwrap

HERE = Path(__file__).resolve().parent
root = HERE.parents[1]
PDF = HERE / "Mimir-4.0.0.pdf"


def read(path):
    return (HERE / path).read_text(encoding="utf8")


def string(value):
    return json.dumps(value, ensure_ascii=False)


# GROUPS
src = {}
for path in sorted((root / "spec").rglob("*.lagda.md")):
    key = path.name.removesuffix(".lagda.md")
    if key in src:
        raise ValueError(f"Duplicate module index key {key} at {path}")
    src[key] = read(path)

guide = (
    read(root / "SPEC-READING-GUIDE.md")
    .split("## Decision index\n")[1]
    .split("## Correspondence table")[0]
)
groups = {}
for i, s in enumerate(re.split(r"^### ", guide, flags=re.M)[1:]):
    groups[str(i)] = (
        s.splitlines()[0],
        re.findall(r"\(spec/Mimir/(\w+)\.lagda\.md\)", s),
    )
groups["A"] = ("The application contract", ["Mimir", "ApplicationBehavior"])
groups["C"] = ("Checking the inventory", ["Coverage"])
groups["O"] = ("Finding the next action", ["OperatorRecovery"])
groups["H"] = (
    "Who can answer a question?",
    ["QuestionAdmission", "HandoffRecovery", "ReminderHold"],
)
groups["12"] = (
    groups["12"][0],
    [k for k in groups["12"][1] if k not in groups["H"][1]],
)
# These topics sit outside the numbered decision index in the reading guide.
groups["purpose"] = (
    "From purpose to execution",
    ["Purpose", "PurposeEvidence", "Execution", "ServiceExecution", "PublicGuarantees"],
)
groups["writes"] = (
    "Preserving an observation",
    ["Journal", "CommitAudit", "LiveStore"],
)
groups["recovery"] = (
    "Recovering embedding coverage",
    ["EncoderWindows", "IndexAudit", "SearchMaintenance", "DispatchOrder", "ServiceQueue"],
)
groups["search"] = (
    "Delivering search results",
    ["ReadProgram", "RankingIntegrity", "SearchDelivery", "SearchProjection", "SharedEncoder"],
)
groups["effects"] = ("Tool effects and permissions", ["McpAnnotations"])
groups["evaluation"] = (
    "Measuring service and search quality",
    ["Workload", "ServiceMeter", "Allowance", "StableService", "SearchBudget", "ReleaseEvidence"],
)
chap = []
for s in re.split("^# ", read("chapters.md"), flags=re.M)[1:]:
    head, body = s.split("\n", 1)
    name, g = head.split(" | ")
    chap.append((name, g.split(), body))
order = [k for _, gs, _ in chap for g in gs for k in groups[g][1]]
counts = Counter(order)
if not src or counts != Counter(src.keys()):
    raise ValueError(
        f"Book module coverage mismatch. Unassigned {sorted(src.keys() - counts.keys())}, "
        f"missing sources {sorted(counts.keys() - src.keys())}, "
        f"repeated {sorted(k for k, v in counts.items() if v > 1)}"
    )
title = {k: re.search(r"^# (.*)$", s, re.M)[1] for k, s in src.items()}
proof = re.compile(r"(?ms)^```agda[ \t]*\n(.*?)^```[ \t]*$")


def wrap(code):
    """Keep source indentation. Hang continuations two columns further in."""
    lines = []
    for line in code.expandtabs(4).splitlines():
        indent = len(line) - len(line.lstrip())
        lines.extend(
            textwrap.wrap(
                line,
                width=98,
                subsequent_indent=" " * min(indent + 2, 32),
                break_on_hyphens=False,
                replace_whitespace=False,
            )
            or [""]
        )
    return "\n".join(lines)


def render():
    blocks = []
    parts = [body for _, _, body in chap]
    for key in order:

        def save(match):
            blocks.append(match[1])
            return f"\n\nMIMIRBLOCK{len(blocks)}\n\n"

        prose = proof.sub(save, src[key])
        parts.append(re.sub(r"^# .*$", "", prose, count=1, flags=re.M))

    md = "\n\nMIMIRBREAK\n\n".join(parts)
    result = subprocess.run(
        ["pandoc", "-f", "gfm", "-t", "typst", "--wrap=none"],
        input=md.encode(),
        stdout=subprocess.PIPE,
        check=True,
    )
    texts = result.stdout.decode().split("MIMIRBREAK")
    assert len(parts) == len(texts)

    def reference(match):
        target, caption = match.groups()
        if target.startswith("https://"):
            return match[0]
        if target.startswith("../../"):
            return f"{caption} (#raw({string(target[6:])}))"
        key = (
            Path(target.split("#")[0]).name.removesuffix(".lagda.md")
            if not target.startswith("#")
            else target[1:]
        )
        assert key in src, target
        fragment = target.partition("#")[2]
        if fragment and not target.startswith("#"):
            if re.fullmatch("L[0-9]+", fragment):
                caption += f" (line {fragment[1:]})"
            else:
                key += "-" + fragment
        return f"#xref(<{key}>)[{caption}]"

    def body(text, key):
        text = re.sub(
            r"(?m)^==+ (.+)\n<([^>]+)>",
            lambda m: f"#subhead[{m[1]}] <{key}-{m[2]}>",
            text,
        )
        text = re.sub(r'#link\("([^"]+)"\)\[([^\]]*)\]', reference, text)
        text = re.sub(r"#link\(<(\w+)>\)", r"#xref(<\1>)", text)

        def listing(m):
            n = int(m[1])
            return f'#listing("{n:03}", {string(wrap(blocks[n-1]))})'

        return re.sub(r"MIMIRBLOCK(\d+)", listing, text)

    out = [read("layout.typ")]
    emit = out.append
    for i, (name, _, _) in enumerate(chap, 1):
        emit(f'#row("{i:02}", {string(name)}, <ch{i}>, <ref{i}>)')
    emit("#endcontents()")
    for i, (name, _, _) in enumerate(chap, 1):
        emit(f'#chapter("{i:02}", {string(name)}) <ch{i}>')
        emit(body(texts[i - 1], f"ch{i}"))
        emit(f"#nextref(<ref{i}>)")
    emit('#part("Reading aid", "Glossary") <glossary>')
    for line in read("terms.txt").splitlines():
        word, key, meaning = line.split("|")
        emit(f"#term({string(word)}, <{key}>, {string(meaning)})")
    emit("#set text(size: 11pt)\n#set par(leading: 0.52em, spacing: 0.75em)")
    for i, (name, gs, _) in enumerate(chap, 1):
        emit(f'#part("Reference  /  {i:02}", {string(name)}) <ref{i}>')
        for g in gs:
            group, keys = groups[g]
            emit(f"#group({string(group)})")
            for key in keys:
                emit(f'#topic("{key}", {string(title[key])}) <{key}>')
                emit(body(texts[len(chap) + order.index(key)], key))
    emit('#part("Reference", "Module index") <index>\n#columns(2, gutter: 24pt)[')
    for key in sorted(src, key=str.lower):
        emit(f'#entry("{key}", <{key}>)')
    emit("]")
    document = "\n\n".join(out)
    assert document.count("#listing(") == len(blocks)
    return document


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "book.typ"
        source.write_text(render(), encoding="utf8")
        subprocess.run(
            [
                "typst",
                "compile",
                "--ignore-system-fonts",
                "--creation-timestamp",
                "0",
                "--diagnostic-format",
                "short",
                str(source),
                str(PDF),
            ],
            check=True,
        )
    print(f"{PDF.name} · {len(chap)} chapters · {len(order)} modules")
