# Mimir 3.5.0 — How a team learns from experience

Open [Mimir-3.5.0.html](Mimir-3.5.0.html) in a modern browser. The book runs locally without a server or network. Press / to search by chapter, module, phrase or Agda name. Enter follows the first result. Escape closes search.

## Rebuild

From this directory, use Python 3 and Pandoc on your PATH. This edition was built with Python 3.13.18 and Pandoc 3.7.0.2. No Python packages are required.

```sh
python3 build.py
python3 verify.py
```

The first command writes Mimir-3.5.0.html here. The second checks internal links, unique IDs, index coverage and the exact text of each Agda block against the repository sources. Run with assertions enabled. The checks concern the book. They do not type-check Agda or exercise the application.

## Sources and editorial choices

The [specification](../../spec/) contains all 271 literate Agda files from Mimir revision 799ab563324601aaf61056a33897097fba0f82f1. The [reading guide](../../SPEC-READING-GUIDE.md) supplies the original decision groups.

`chapters.md` contains the fictional case study. Each heading ends with the decision groups in reading order. Numbers refer to the zero-based position in the guide. A covers the aggregate and application contract, C the inventory and O operator recovery. H collects the human-question and handoff rules from the worker group. The builder checks that each module belongs to exactly one chapter.

The source sections use module titles as disclosure labels, render Markdown, and preserve Agda in place. Local specification links lead to modules, sections or lines. References to implementation files display their repository paths. The original external pgvector documentation link requires a network connection if followed. The glossary lives in terms.txt. The layout and search logic live in template.html and reader.js.
