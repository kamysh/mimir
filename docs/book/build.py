from pathlib import Path
from html import escape as esc, unescape
from collections import Counter
import re, subprocess, os
os.chdir(Path(__file__).resolve().parent)
root = Path(__file__).resolve().parents[2]
revision='799ab563324601aaf61056a33897097fba0f82f1'
def read(p): return Path(p).read_text(encoding='utf8')
def link(target,text): return f'<a href="#{target}">{esc(text)}</a>'
def render(parts):
    md='\n\nMIMIRBOOKBREAK\n\n'.join(parts)
    out=subprocess.run(['pandoc','-f','gfm','-t','html5','--wrap=none','--no-highlight'],input=md.encode(),stdout=subprocess.PIPE,check=True).stdout.decode()
    chunks=out.split('<p>MIMIRBOOKBREAK</p>')
    assert len(parts)==len(chunks)
    return chunks
src={p.name.split('.')[0]:read(p) for p in sorted((root / 'spec').rglob('*.lagda.md'))}
guide=read(root / 'SPEC-READING-GUIDE.md').split('## Decision index\n')[1].split('## Correspondence table')[0]
groups={}
for i,s in enumerate(re.split(r'^### ',guide,flags=re.M)[1:]):
    groups[str(i)]=(s.splitlines()[0],re.findall(r'\(spec/Mimir/(\w+)\.lagda\.md\)',s))
groups['A']=('The application contract',['Mimir','ApplicationBehavior'])
groups['C']=('Checking the inventory',['Coverage'])
groups['O']=('Finding the next action',['OperatorRecovery'])
groups['H']=('Who can answer a question?',['QuestionAdmission','HandoffRecovery','ReminderHold'])
groups['12']=(groups['12'][0],[k for k in groups['12'][1] if k not in groups['H'][1]])
chap=[]
for s in re.split('^# ',read('chapters.md'),flags=re.M)[1:]:
    head,body=s.split('\n',1)
    name,g=head.split(' | ')
    chap.append((name,g.split(),body))
order=[k for _,gs,_ in chap for g in gs for k in groups[g][1]]
assert Counter(order)==Counter(src.keys()),(set(src)-set(order),[k for k,v in Counter(order).items() if v>1])
title={k:re.search(r'^# (.*)$',s,re.M)[1] for k,s in src.items()}
proof=re.compile(r'(?ms)^```agda[ \t]*\n(.*?)^```[ \t]*$')
blocks=[]
def block(m):
    blocks.append((k,src[k].count('\n',0,m.start())+2,m[1]))
    return '\n\nMIMIRPROOF'+str(len(blocks))+'\n\n'
texts=[]
for k in order:
    texts.append(proof.sub(block,re.sub(r'^# .*$','',src[k],count=1,flags=re.M)))
chunks=render([c[2] for c in chap]+texts)
def ref(m):
    target=m[1]
    if target.startswith(('#','https://')): return m[0]
    if target.startswith('../../'):
        return 'href="https://github.com/kamysh/mimir/blob/'+revision+'/'+target[6:]+'"'
    p,_,section=target.partition('#')
    key=Path(p).name.removesuffix('.lagda.md')
    assert key in src,target
    return 'href="#'+key+('--'+section if section else '')+'"'
def code(m):
    module,start,raw=blocks[int(m[1])-1]
    assert k==module
    data=''
    for i,line in enumerate(raw.splitlines(True),start):
        val=esc(line,quote=False)
        if k in ('ApplicationProtocol','ApplicationStore'): val=f'<span id="{k}--L{i}">{val}</span>'
        data+=val
    return f'<details class="proof" id="agda-{m[1]}"><summary>Agda · {len(raw.splitlines())} lines</summary><pre tabindex="0"><code>{data}</code></pre></details>'
def heading(m):
    name=m[2]
    slug=re.sub(r'[^\w -]','',unescape(re.sub('<.*?>','',name)).lower()).replace(' ','-')
    ids[slug]+=1
    suffix='' if ids[slug]==1 else '-'+str(ids[slug]-1)
    return f'<h5 id="{k}--{slug}{suffix}">{name}</h5>'
articles=[]
nav=''
index={}
for i,(name,gs,body) in enumerate(chap,1):
    number=f'{i:02}'
    cid='ch'+number
    nav+=f'<a href="#{cid}"><b>{number}</b>{esc(name)}</a>'
    text=f'<section id="{cid}" class="chapter"><small>Chapter {number}</small><h2>{esc(name)}</h2><div class="essay">{chunks[i-1]}</div>'
    n=sum(len(groups[g][1]) for g in gs)
    text+=f'<details class="library"><summary>Read the specification <em>{n} modules</em></summary>'
    for g in gs:
        label,keys=groups[g]
        text+='<h3>'+esc(label)+'</h3>'
        for k in keys:
            ids=Counter()
            part=chunks[len(chap)+order.index(k)]
            part=re.sub(r'<h(\d)[^>]*>(.*?)</h\1>',heading,part)
            part=re.sub(r'<a href="(?:\.\./){2}([^"]+)">(.*?)</a>',r'\2 (<code>\1</code>)',part)
            part=re.sub(r'href="([^"]+)"',ref,part)
            part=re.sub(r'<p>MIMIRPROOF(\d+)</p>',code,part)
            index[k]=f'<li>{link(k,k)} {link(cid,number)}</li>'
            text+=f'<details class="module" id="{k}"><summary>{esc(title[k])}<em>{k}</em></summary><div class="source">{part}<footer>{link(cid,"↑ Chapter "+number)} {link(k,"` "+k)}</footer></div></details>'
    nxt='ch'+f'{i+1:02}' if i<len(chap) else 'glossary'
    text+='</details><footer>'+link('top','↑ Contents')+link(nxt,(chap[i][0] if i<len(chap) else 'Glossary')+' →')+'</footer></section>'
    articles.append(text)
terms=''
for line in read('terms.txt').splitlines():
    word,target,meaning=line.split('|')
    terms+=f'<dt>{link(target,word)}</dt><dd>{esc(meaning)}</dd>'
page=read('template.html').replace('@@JS@@',read('reader.js'))
for marker,value in [('NAV',nav),('TERMS',terms),('INDEX',''.join(index[k] for k in sorted(index,key=str.lower))),('ARTICLES',''.join(articles)),('HASH',revision)]:
    page=page.replace('@@'+marker+'@@',value)
assert 'MIMIRPROOF' not in page and page.count('class="proof"')==len(blocks)
Path('Mimir-3.5.0.html').write_text(page,encoding='utf8')
print(len(chap),'chapters',len(index),'modules',len(blocks),'Agda blocks')
