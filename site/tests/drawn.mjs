/* node site/tests/drawn.mjs [accept] : every order that the pages give to their canvases, compared with those written in drawn.txt.
   The clock is false and the chance is always the same, so each frame is the same on every visit: a radius, a colour or a moment that changes by one is seen,
   also in the middle of a movement. After a change on purpose look at the pages, run it with accept, and read the difference: only what was meant may change.
   Needs a server; test.py starts one. */
import { existsSync, readFileSync, writeFileSync } from 'node:fs'; import { join } from 'node:path'; import { SITE, done, tab } from './chrome.mjs';
const FILE = join(SITE, 'tests/drawn.txt'), FRAMES = [1, 4, 10, 18, 30, 50, 90, 160, 280];
/* the helper of the board thinks on a thread of its own, by the true clock: without it the page does its work itself. A page that scrolls smoothly, and a strip that slides, go by that clock too: here they are there at once */
const CLOCK = `(()=>{delete window.Worker;const to=window.scrollTo.bind(window);window.scrollTo=o=>to({...o,behavior:'instant'});const go=Element.prototype.animate;Element.prototype.animate=function(...a){const x=go.apply(this,a);x.finish();return x};let s=7;Math.random=()=>(s=s*16807%2147483647)/2147483647;try{sessionStorage.setItem('told',1)}catch{}
const D=window.__drawn={t:1000,heard:0,open:0,real:requestAnimationFrame.bind(window),later:window.setTimeout.bind(window)},Q=new Map,logs=new WeakMap;let id=0;performance.now=()=>D.t;window.requestAnimationFrame=f=>{Q.set(++id,f);return id};window.cancelAnimationFrame=i=>Q.delete(i);
/* a wait of the page ends by the false clock too: by the true one it would end some frames sooner or later when the computer is busy */
const W=new Map;let wid=0;window.setTimeout=(f,ms=0,...a)=>{W.set(++wid,[D.t+Math.max(0,+ms||0),()=>f(...a)]);return wid};window.clearTimeout=i=>W.delete(i);D.due=()=>{for(const [i,[at,f]] of [...W].sort((a,b)=>a[1][0]-b[1][0]||a[0]-b[0]))if(at<=D.t&&W.delete(i))f()};
/* a file that is on its way is waited for */{const get=window.fetch;window.fetch=async(...a)=>{D.open++;try{const r=await get(...a);r.clone().arrayBuffer().catch(()=>{}).then(()=>D.open--);return r}catch(e){D.open--;throw e}}}
/* what the browser says about sizes and places waits, and is heard before the false frames in the order in which the page asked: else it would come at another moment every time */
let late=[],born=0;for(const k of ['IntersectionObserver','ResizeObserver'])window[k]=class extends window[k]{constructor(f,o){const me=born++;super((...a)=>{D.heard++;late.push([me,()=>f(...a)])},o)}};D.hear=()=>{const L=late.sort((a,b)=>a[0]-b[0]);late=[];for(const [,f] of L)f();return L.length};
D.step=()=>{D.t+=16;D.due();const L=[...Q.values()];Q.clear();for(const f of L)f(D.t)};
/* a sum of everything that was said to a canvas since it was last wiped */
const log=c=>{let l=logs.get(c);if(!l)logs.set(c,l={h:5381,n:0});return l},add=(l,v)=>{l.h=Math.imul(l.h^v,16777619)^l.h>>>13},put=(l,v)=>{if(typeof v==='number')add(l,Math.round(v*100));else if(typeof v==='string')for(let i=0;i<v.length;i++)add(l,v.charCodeAt(i));else if(v instanceof HTMLCanvasElement||window.OffscreenCanvas&&v instanceof OffscreenCanvas)add(l,log(v).h);else if(v instanceof ImageData){const d=new Int32Array(v.data.buffer);for(let i=0;i<d.length;i++)add(l,d[i])}else if(v instanceof Path2D||v==null||typeof v==='boolean')add(l,v?1:0);else if(typeof v==='object'&&v.length!==undefined)for(let i=0;i<v.length;i++)put(l,v[i])};
const wrap=(P,names,wipe)=>{for(const k of names){const f=P[k];if(typeof f!=='function')continue;P[k]=function(...a){const c=this.canvas,l=log(c);if(wipe(k,a,c)){l.h=5381;l.n=0}put(l,k);for(const v of a)put(l,v);l.n++;return f.apply(this,a)}}};
const names=P=>Object.getOwnPropertyNames(P).filter(k=>{const d=Object.getOwnPropertyDescriptor(P,k);return typeof d.value==='function'&&k!=='constructor'});
for(const C of [CanvasRenderingContext2D,window.OffscreenCanvasRenderingContext2D].filter(Boolean)){const P=C.prototype;wrap(P,names(P).filter(k=>!/^(get|is|measure|create)/.test(k)),(k,a,c)=>k==='clearRect'&&!a[0]&&!a[1]);for(const k of Object.getOwnPropertyNames(P)){const d=Object.getOwnPropertyDescriptor(P,k);if(d.set)Object.defineProperty(P,k,{...d,set(v){const l=log(this.canvas);put(l,k);put(l,v);d.set.call(this,v)}})}}
/* the triangles are sent first, and then the canvas is wiped and painted: a drawing begins with what is sent */
{const P=WebGL2RenderingContext.prototype;wrap(P,names(P).filter(k=>/^(uniform\\d|uniformM|bufferD|bufferS|draw|clear$|blendF)/.test(k)),k=>k==='bufferData')}
D.see=()=>{const L=[],rest={n:0,h:5381};document.querySelectorAll('canvas').forEach(c=>{const l=log(c),k=c.id||c.dataset.room||(c.classList.contains('glass')?'glass':'');if(k)L.push([k,l.n,l.h>>>0]);else{add(rest,l.h);rest.n+=l.n}});if(rest.n)L.push(['the small ones',rest.n,rest.h>>>0]);/* the words, the lines of an svg, what is chosen, pressed or in reach of a key. Three things go by the true clock and are left out: the note by hand, the wait of each picture of the table, and the colour of a button or of a number while the fill slides under it (what is chosen is said by aria-pressed, and by the place of the fill) */const w={n:0,h:5381};put(w,document.querySelector('main').innerHTML.replace(/\\?v=\\w+/g,'').replace(/<svg class="scrawl"[^]*?<\\/svg>/g,'').replace(/ style="(transition-delay:[^"]*)?"/g,'').replace(/(<(?:button|th)[^>]*?) class="(cur ?)?(on)?"/g,'$1'));L.push(['page',0,w.h>>>0]);return L};})()`;
const press = s => `document.querySelector(${JSON.stringify(s)}).click()`;
const PAGES = {
  'p/erdos_0835-proof.html': [['open', ''], ['piece by piece', press('.hold .tray button:nth-of-type(2)')], ['a piece', `climb.pick([3])`], ['higher', `climb.pick([3,0])`], ['far away', `climb.lead(climb.A.findIndex(p=>p.n.endsWith('.isStarter_missedPairs')))`], ['pointed at', `climb.tree.lit=climb.A[climb.tree.m.at(climb.way)].u[0];climb.tree.wake()`], ['the whole proof', press('.hold .tray button:nth-of-type(1)')], ['next', press('#next')], ['down', `climb.pick([])`]],
  'experiences.html': [['open', '']]
};
const L = [], jobs = []; let bad = 0;
for (const [size, o] of [['desktop', { w: 1440, h: 900 }], ['phone', { w: 390, h: 844, touch: true }], ['dark', { w: 1000, h: 700, dark: true }], ['without motion', { w: 1200, h: 800, calm: true }]]) for (const [page, S] of Object.entries(PAGES)) jobs.push(async () => {
  const t = await tab({ ...o, scale: 2, own: true }); await t.S('Page.addScriptToEvaluateOnNewDocument', { source: CLOCK }); await t.go(page, 300); await t.js('document.fonts.ready.then(()=>1)');
  for (const [name, js] of S) {
    /* the page sees the change in true frames, and then moves in false ones, as many as the longest movement needs */
    const R = await t.js(`(async()=>{${js};const D=__drawn,O=new Map,frame=()=>new Promise(r=>D.real(()=>D.later(r)));do for(let quiet=0,n=-1;quiet<8;quiet++){await frame();if(D.heard!==n||D.open){n=D.heard;quiet=0}}while(D.hear());const ch=new MessageChannel,wait=()=>new Promise(r=>{ch.port1.onmessage=r;ch.port2.postMessage(0)}),F=${JSON.stringify(FRAMES)};for(let i=1;i<=F[F.length-1];i++){D.step();await wait();if(F.includes(i))for(const [n,k,h] of D.see()){const a=O.get(n)||[];a.push(k,h);O.set(n,a)}}return [...O]})()`).catch(e => { bad++; console.log('  PROBLEM', page, name, e.message.split('\n')[0]); return []; });
    for (const [canvas, a] of R) { let h = 5381; for (const v of a) h = Math.imul(h ^ v, 16777619) ^ h >>> 13; L.push(`${page.slice(0, -5)}, ${size}, ${name}, ${canvas} | ${a[a.length - 2]} orders at the end | ${(h >>> 0).toString(16).padStart(8, '0')}`); }
  }
  if (t.errors.length) { bad++; console.log('  PROBLEM', page, t.errors[0]); } await t.close();
});
await Promise.all(Array.from({ length: 4 }, async () => { while (jobs.length) await jobs.shift()(); })); L.sort();
if (process.argv[2] === 'accept' && bad) console.log('Nothing is written: first the pages must work');
else if (process.argv[2] === 'accept') { writeFileSync(FILE, L.join('\n') + '\n'); console.log(L.length, 'drawings written in', FILE); }
else {
  const was = new Map((existsSync(FILE) ? readFileSync(FILE, 'utf8') : '').split('\n').filter(Boolean).map(l => [l.split(' | ')[0], l])), now = new Map(L.map(l => [l.split(' | ')[0], l])), diff = [...now].filter(([k, l]) => was.get(k) !== l).map(([k]) => k).concat([...was.keys()].filter(k => !now.has(k)));
  for (const k of diff.slice(0, 12)) console.log('  PROBLEM', k, was.has(k) ? now.has(k) ? 'is drawn in another way' : 'is not drawn any more' : 'is new'); bad += diff.length;
  console.log(bad ? `${bad} drawings are not those of drawn.txt. If the change is on purpose: node site/tests/drawn.mjs accept` : `${L.length} drawings in ${FRAMES.length} moments each are the same to the last order`);
}
done(bad ? 1 : 0);
