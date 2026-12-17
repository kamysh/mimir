const $=id=>document.getElementById(id), all=q=>Array.from(document.querySelectorAll(q))
const dialog=$('search'), input=$('query'), toc=$('toc')
function menu(show){
  toc.classList.toggle('show',show)
  $('menu').setAttribute('aria-expanded',String(show))
}
function reveal(hash){
  const el=$(hash.slice(1))
  if(!el) return
  for(let p=el;p;p=p.parentElement) if(p.tagName==='DETAILS') p.open=true
  el.scrollIntoView()
}
document.addEventListener('click',e=>{
  const a=e.target.closest('a[href^="#"]')
  if(!a) return
  menu(false)
  if(dialog.open) dialog.close()
  reveal(a.hash)
})
addEventListener('hashchange',()=>reveal(location.hash))
$('menu').onclick=()=>menu(!toc.classList.contains('show'))
const normalize=s=>s.toLowerCase().replace(/\s+/g,' ')
let data
function filter(){
  const q=normalize(input.value.trim())
  $('hits').replaceChildren()
  let n=0
  const rank=([id,label])=>!q?0:normalize(id)===q?0:normalize(label).includes(q)?1:2
  for(const [id,label,raw,full] of data.slice().sort((a,b)=>rank(a)-rank(b))){
    if(!q && !/^ch\d\d$/.test(id)) continue
    const pos=full.indexOf(q)
    if(pos<0) continue
    const a=document.createElement('a')
    const proof=q && $(id).classList.contains('module') && !normalize(label+' '+id).includes(q) && Array.from($(id).querySelectorAll('.proof')).find(p=>normalize(p.textContent).includes(q))
    a.href='#'+(proof?proof.id:id)
    a.textContent=label
    if(q){
      const sub=document.createElement('span')
      sub.textContent=(pos>45?'…':'')+raw.slice(Math.max(0,pos-45),pos+q.length+68)+'…'
      a.append(sub)
    }
    $('hits').append(a)
    n++
  }
  $('count').textContent=q?n+(n===1?' match':' matches'):'Contents'
}
function search(){
  menu(false)
  if(!data){
    data=[]
    for(const el of all('.chapter,.module,#glossary,#edition')){
      const chapter=el.classList.contains('chapter')
      const label=el.querySelector('h2,summary').firstChild.textContent
      const text=chapter?el.querySelector('.essay').textContent:el.textContent
      const raw=(el.id+' '+label+' '+text).replace(/\s+/g,' ')
      data.push([el.id,label+' · '+el.id,raw,normalize(raw)])
    }
  }
  filter()
  dialog.showModal()
  input.select()
}
$('find').onclick=$('mobile').onclick=search
$('close').onclick=()=>dialog.close()
input.oninput=filter
input.onkeydown=e=>{if(e.key==='Enter') $('hits').querySelector('a')?.click()}
document.addEventListener('keydown',e=>{
  if(e.key==='Escape') menu(false)
  if(e.key==='/'&&!dialog.open&&!e.ctrlKey&&!e.altKey&&!e.metaKey){e.preventDefault();search()}
})
const links=all('nav a')
let queued=false
function mark(){
  queued=false
  let current
  for(const a of links) if($(a.hash.slice(1)).getBoundingClientRect().top<innerHeight*.38) current=a
  if($('glossary').getBoundingClientRect().top<innerHeight*.38) current=null
  for(const a of links) if(a===current) a.setAttribute('aria-current','location');else a.removeAttribute('aria-current')
}
addEventListener('scroll',()=>{if(!queued){queued=true;requestAnimationFrame(mark)}})
document.body.classList.add('active')
reveal(location.hash)
mark()
