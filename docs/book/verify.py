from html.parser import HTMLParser
from pathlib import Path
import os, re
os.chdir(Path(__file__).resolve().parent)
root = Path(__file__).resolve().parents[2]
class Reader(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids=set()
        self.links=[]
        self.modules={}
        self.current=None
        self.inside=False
        self.index=[]
        self.chapters=[]
    def handle_starttag(self,tag,pairs):
        attrs=dict(pairs)
        if 'id' in attrs:
            ident=attrs['id']
            assert ident not in self.ids,ident
            self.ids.add(ident)
        if attrs.get('class')=='chapter': self.chapters.append(attrs['id'])
        if attrs.get('class')=='module':
            self.current=attrs['id']
            self.modules[self.current]=[]
        if tag=='pre':
            self.inside=True
            self.modules[self.current].append('')
        if tag=='a':
            h=attrs['href']
            assert h.startswith(('#','https://github.com/pgvector/')),h
            if h.startswith('#'): self.links.append(h[1:])
        assert not attrs.get('src')
    def handle_data(self,s):
        if self.inside: self.modules[self.current][-1]+=s
    def handle_endtag(self,tag):
        if tag=='pre': self.inside=False
reader=Reader()
page=Path('Mimir-3.5.0.html').read_text(encoding='utf8')
reader.feed(page)
reader.close()
assert not set(reader.links)-reader.ids,set(reader.links)-reader.ids
assert len(reader.chapters)==12
paths=list((root / 'spec').rglob('*.lagda.md'))
assert len(paths)==len(reader.modules)==271
index=page.split('<section id="index">')[1].split('</section>')[0]
for p in paths:
    key=p.name.split('.')[0]
    assert index.count('href="#'+key+'"')==1,key
    actual=reader.modules[key]
    expected=[]
    for line in p.read_text(encoding='utf8').splitlines(True):
        if line.strip()=='```agda': block=[]
        elif line.strip()=='```': expected.append(''.join(block)); block=None
        elif 'block' in globals() and block is not None: block.append(line)
    assert actual==expected and len(expected)>0,key
print(len(reader.links),'internal links resolved;',len(reader.modules),'modules indexed;',sum(map(len,reader.modules.values())),'blocks matched exactly')
