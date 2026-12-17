#let pine = rgb("#153e3c")
#let ink = rgb("#183132")
#let rust = rgb("#984625")
#let fog = rgb("#e7eeea")
#let cream = rgb("#fcf5df")
#let mono = "DejaVu Sans Mono"
#set document(title: "Mimir — How a team learns from experience", author: "Mimir", date: none)
#set text(font: ("Libertinus Serif", "New Computer Modern Math", mono), size: 13.5pt, fill: ink, lang: "en")
#set par(leading: 0.59em, spacing: 0.9em)
#let tag(body, color: rust) = text(font: mono, size: 8.6pt, tracking: .07em, fill: color, upper(body))
#let folio(ref) = context counter(page).at(ref).first()
#let xref(ref, body) = link(ref)[#body#box[#text(size: .78em, fill: rust)[~(p.~#folio(ref))]]]
#show link: set text(fill: rust)
#show heading: set text(font: "Libertinus Serif", fill: pine)
#show raw: set text(font: (mono, "New Computer Modern Math", "Libertinus Serif"))
#show quote.where(block: true): it => block(inset: 13pt, stroke: (left: 2pt + rust), fill: rgb("#f6f2e8"), width: 100%, it.body)
#show table: set text(size: 9.5pt)
#set table(stroke: .5pt + rgb("#bbc9c5"), inset: 5pt)
#let running() = {
  let markers = query(metadata).filter(it => it.location().page() <= here().page())
  if markers.len() == 0 { "Reading guide" } else { markers.last().value }
}
#set page(paper: "a4", margin: (x: 55pt, y: 57pt), fill: pine)
#place(top + left, dy: 11pt)[#tag("The Mimir specification", color: cream)]
#v(86pt)
#text(size: 93pt, fill: cream, tracking: -.04em)[Mimir]
#v(-20pt)
#text(size: 32pt, fill: cream)[How a team learns\ from experience]
#place(horizon + right, dy: 126pt, dx: -170pt, {
  for radius in (25, 49, 75, 101, 129, 157) {
    place(center + horizon, circle(radius: radius * 1pt, stroke: .75pt + rgb("#70a499")))
  }
  place(center + horizon, dx: 81pt, line(start: (-162pt, 162pt), end: (162pt, 0pt), stroke: 1pt + cream))
  for n in (-140, -67, 0, 90, 140) {
    place(center + horizon, dx: n * 1pt, dy: -n * .5pt, circle(radius: 4pt, fill: rgb("#f3b185")))
  }
})
#v(1fr)
#line(length: 100%, stroke: .6pt + cream)
#tag("Literate Agda   /   Version 3.5.0", color: cream)
#pagebreak()
#set page(fill: white, header: context [
  #tag("Mimir   /   3.5.0", color: pine)#h(1fr)#tag(running(), color: pine)
  #v(4pt)
  #line(length: 100%, stroke: .55pt + rgb("#b8c8c2"))
], footer: context [
  #link(<contents>)[#tag("Contents")] #h(12pt) #link(<index>)[#tag("Module index")] #h(1fr) #text(size: 11pt, weight: "bold")[#counter(page).display()]
])
#let part(kind, title) = {
  pagebreak(weak: true)
  metadata(title)
  tag(kind)
  let prefix = if kind.starts-with("Reference  /") { "Rules · " } else { "" }
  block(above: 12pt, below: 20pt, sticky: true, heading(level: 1, text(size: 29pt, prefix + title)))
}
#let chapter(no, title) = part("Chapter  /  " + no, title)
#let group(title) = block(sticky: true, above: 22pt, below: 9pt, [
  #line(length: 100%, stroke: 1pt + rust)
  #heading(level: 2, text(size: 18pt, fill: rust, title))
])
#let topic(key, title) = block(sticky: true, above: 17pt, below: 9pt, [
  #text(font: mono, size: 9pt, fill: rust)[#key]
  #v(3pt)
  #heading(level: 3, text(size: 16pt, title))
])
#let subhead(body) = block(sticky: true, above: 12pt, below: 6pt, text(size: 12pt, weight: "bold", body))
#let listing(id, code) = {
  block(sticky: true, above: 9pt, below: 4pt, tag("Agda  /  " + id))
  block(width: 100%, breakable: true, fill: rgb("#f2f6f4"), inset: 8pt, [
    #set text(size: 9.75pt, fill: pine, ligatures: false, hyphenate: false)
    #set par(leading: .48em)
    #raw(code, block: true)
  ])
}
#let term(word, target, meaning) = block(breakable: false, [
  #set text(size: 12pt)
  #xref(target, strong(word)) #h(6pt) #meaning
])
#let entry(name, target) = block(above: 4pt, below: 4pt, link(target, [
  #text(size: 10pt, fill: ink)[#name] #box(width: 1fr, repeat[.]) #text(size: 9pt)[#folio(target)]
]))
#let row(n, title, story, ref) = block(above: 8pt, below: 8pt, [
  #grid(columns: (29pt, 1fr, 50pt, 72pt), align: (left, left, right, right),
    tag(n), link(story, text(fill: ink, title)), link(story, folio(story)), link(ref, folio(ref)))
])
#let nextref(target) = {
  v(1fr)
  line(length: 100%, stroke: .6pt + rgb("#bccbc6"))
  link(target)[#tag("Read the formal rules") #h(1fr) #text(size: 11pt)[Page #folio(target)]]
}
#let endcontents() = [
  #v(10pt)
  #entry("Glossary", <glossary>)
  #entry("Alphabetical module index", <index>)
  #v(22pt)
  #subhead[How to read this edition]
  #text(size: 11.5pt)[The twelve chapters follow Ada and her team through a fictional investigation. Read them in sequence or jump to the corresponding reference pages for the original specification. Each numbered Agda listing appears beside the explanation it formalizes. The page numbers work even when a viewer disables links.

  The proofs establish properties of the model. To check how the application implements those rules, start with the specification reading guide in the repository. Line numbers refer to the sources in this edition. The listings come from the literate sources in the same checkout.]
]
#heading(level: 1, text(size: 36pt)[Contents]) <contents>
#v(9pt)
#grid(columns: (1fr, 50pt, 72pt), align: (left, right, right), tag("Chapters"), tag("Story"), tag("Rules"))
#line(length: 100%, stroke: .7pt + rust)
