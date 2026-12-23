# Mimir 5.1.0 — How a team learns from experience

[Read the PDF](Mimir-5.1.0.pdf). Page 2 lists each chapter twice, once by the
page where the story begins and once by the page where its formal rules begin.
The glossary follows the story. The alphabetical index at the back gives a
page number for each module. Download the file to use the PDF bookmarks and
internal links in a reader that supports them.

## Rebuild

Run these commands from `docs/book/` in a checkout of this edition. The build
uses Python 3.13.18, Pandoc 3.7.0.2 and Typst 0.14.2. Typst uses its bundled
fonts and a fixed creation timestamp. Verification also needs the Python
package `pypdfium2` 5.7.0.

```sh
python3 build.py
python3 verify.py
git diff --exit-code -- Mimir-5.1.0.pdf
```

The last command checks that the rebuilt PDF matches the committed edition.
Run it from a clean checkout using the same tool versions.

The verifier reads the PDF itself. It checks text margins, running headers,
page numbers, internal link destinations, the printed contents, module
bookmarks and index entries. It counts Agda listings directly in the literate
files and compares each one with the PDF in source order, ignoring whitespace
because long lines wrap. Use the original literate files for type checking and
for indentation-sensitive code.

## How the book is assembled

The twelve chapters in [chapters.md](chapters.md) follow a fictional team. The
[glossary](terms.txt) links the vocabulary of the story to the relevant formal
modules. The [layout](layout.typ) sets the typography, bookmarks and
navigation.

The formal reference includes every [literate Agda module](../../spec/) in the
checkout. The explanations follow individual decisions through the definitions
and proofs. Each chapter heading ends with the groups it covers, numbered from
zero in the [reading guide’s decision
index](../../SPEC-READING-GUIDE.md#decision-index). A adds the aggregate and
application contract, C the inventory and O operator recovery. H brings the
human-question, handoff and reminder rules together. The named groups
`purpose`, `writes`, `recovery`, `search`, `effects` and `evaluation` place
the application guarantees, search and MCP permissions in their chapters.

When adding a module, include its link in the appropriate decision group or,
for a topic outside that index, add its file stem to a group in
[build.py](build.py). Put each new group in one chapter heading. For example,
`effects` places `McpAnnotations` in “Across the tool boundary”. The build
reports unassigned modules, missing files and duplicate assignments. Run the
builder and verifier and review the PDF diff before committing the edition.
