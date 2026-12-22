"""Verify the actual PDF, including bookmarks, links, and typeset code."""

import ctypes
import re
import sys

sys.dont_write_bytecode = True
import pypdfium2 as pdf
import build


def check(ok, message):
    if not ok:
        raise ValueError(message)


def check_links(doc, page):
    raw = pdf.raw
    position = ctypes.c_int()
    link = raw.FPDF_LINK()
    count = 0
    while raw.FPDFLink_Enumerate(page, position, link):
        dest = raw.FPDFLink_GetDest(doc, link)
        if dest:
            target = raw.FPDFDest_GetDestPageIndex(doc, dest)
            check(0 <= target < len(doc), f"Bad destination {target}")
            count += 1
        else:
            action = raw.FPDFLink_GetAction(link)
            check(
                action and raw.FPDFAction_GetType(action) == raw.PDFACTION_URI,
                "Invalid link",
            )
    return count


def inspect(doc):
    links = 0
    pages = {}
    for n in range(1, len(doc) + 1):
        page = doc[n - 1]
        text = page.get_textpage()
        lines = text.get_text_range().splitlines()
        text.close()
        check(lines, f"Blank page {n}")
        if n > 1:
            check(lines[0].startswith("MIMIR / 5.0.0"), f"Header on page {n}")
            check(lines[-1].endswith(f"INDEX {n}"), f"Footer on page {n}")
            pages[n] = "\n".join(lines[1:-1])
        for obj in page.get_objects(filter=[pdf.raw.FPDF_PAGEOBJ_TEXT]):
            left, bottom, right, top = obj.get_bounds()
            check(
                51 <= left
                and right <= page.get_width() - 51
                and bottom >= 8
                and top <= page.get_height() - 8,
                f"Text beyond margins on page {n} at {obj.get_bounds()}",
            )
        links += check_links(doc, page)
        page.close()
    check(links >= 2 * (len(doc) - 1), "Missing navigation links")
    print(f"{len(doc)} pages, {links} internal link annotations")
    return pages


def compact(text):
    return "".join(text.split())


def verify():
    with pdf.PdfDocument(build.PDF) as doc:
        pages = inspect(doc)
        bookmarks = list(doc.get_toc(max_depth=8))
        dests = [b.get_dest().get_index() + 1 for b in bookmarks]
        check(
            all(n in pages for n in dests) and dests == sorted(dests),
            "Bookmark destination order",
        )
        parts = {b.get_title(): n for b, n in zip(bookmarks, dests) if b.level == 0}
        for i, (title, _, _) in enumerate(build.chap, 1):
            row = f"{i:02} {title} {parts[title]} {parts['Rules · '+title]}"
            check(row in pages[2], f"Contents mismatch for {title}")
        modules = [(b.get_title(), n) for b, n in zip(bookmarks, dests) if b.level == 2]
        check(
            len(modules) == len(build.src),
            f"Expected {len(build.src)} module bookmarks, found {len(modules)}",
        )
        entries = "\n".join(t for n, t in pages.items() if n >= parts["Module index"])
        rows = re.findall(r"(\w+)\s*\.{2,}\s*(\d+)", entries)
        check(len(rows) == len(modules), "Module index size")
        index = dict(rows)
        check(index.keys() == build.src.keys(), "Module index differs from source files")
        for key, (title, n) in zip(build.order, modules):
            check(
                compact(title) == compact(build.title[key]), f"Bookmark title for {key}"
            )
            check(
                index[key] == str(n) and key in pages[n], f"Index destination for {key}"
            )
        print(f"{len(bookmarks)} bookmarks, {len(index)} indexed modules")
        text = compact("\n".join(pages.values()))
        code = []
        # Read source fences independently of the renderer so a missed block fails.
        for key in build.order:
            lines = iter(build.src[key].splitlines())
            for line in lines:
                if line.strip() != "```agda":
                    continue
                block = []
                for line in lines:
                    if line.strip() == "```":
                        break
                    block.append(line)
                else:
                    raise ValueError(f"Unclosed Agda listing in {key}")
                code.append("\n".join(block))
        found = text.count("AGDA/")
        check(found == len(code) > 0, f"Expected {len(code)} listings, found {found}")
        cursor = 0
        for i, source in enumerate(code, 1):
            expected = f"AGDA/{i:03}" + compact(source)
            pos = text.find(expected, cursor)
            check(pos >= 0, f"Listing {i} differs from the literate source")
            cursor = pos + len(expected)
        print(f"{len(code)} source listings checked with whitespace removed")
    check(
        f"(docs/book/{build.PDF.name})" in build.read(build.root / "README.md"),
        "README target",
    )


if __name__ == "__main__":
    verify()
