/* node site/tests/browser.mjs [shots-folder] : opens the site in headless Chrome and reports script errors, layout
   shifts, sideways overflow, empty canvases, controls that fail and slow frames, at three sizes and in both themes.
   Optional second argument: use, translated, pages, speed, or part of a page name. Needs a server; test.py starts one.
   rule: in-page, calm, picture-first, search-reason, aim, fields, translated */
import { mkdirSync, readdirSync } from 'node:fs'; import { join } from 'node:path'; import { ROOMS, SITE, WIDE, box, click, drag, key, text, done, out, send, sleep, tab } from './chrome.mjs';
const shots = process.argv[2], only = process.argv[3]; if (shots) mkdirSync(out.shots = shots, { recursive: true });
if (only === 'eval') { const E = process.env, t = await tab({ w: +E.W || 1440, h: +E.H || 900, dark: !!E.DARK, touch: !!E.TOUCH }); await t.go(process.argv[4], +E.WAIT || 2500); console.log(await t.js(process.argv[5]), t.errors.join('\n')); if (shots) await t.shot('eval'); done(0); }
const SIZES = { desktop: { w: 1440, h: 900 }, tablet: { w: 820, h: 1100 }, phone: { w: 390, h: 844, touch: true } }, NARROW = { w: 320, h: 640, touch: true }; let bad = 0; const say = (...x) => { bad++; console.log('  PROBLEM', ...x); };
const run = async (name, size, page, fn, ms) => { if (only && only !== 'speed' && !(name + page).includes(only) || only === 'speed') return; const t = await tab(size); await t.go(page, ms); await fn(t); const blank = await t.js(EMPTY); if (blank) say(name, page, 'empty canvases:', blank); const o = await t.js(WIDE); if (o.length) say(name, page, 'leaves the page:', o.join('; ')); const c = (await t.js('__cls')).filter(x => x[0] > .0005); if (c.length) say(name, page, 'layout shifts', JSON.stringify(c.slice(0, 5))); if (t.errors.length) say(name, page, [...new Set(t.errors)].slice(0, 4).join(' | ')); await t.close(); };
/* canvases on screen that should show something and do not */
const EMPTY = `[...document.querySelectorAll('canvas:not(.glass)')].filter(c=>{const r=c.getBoundingClientRect();if(!r.width||r.bottom<60||r.top>innerHeight-60||!c.width||getComputedStyle(c).visibility==='hidden')return false;const g=c.getContext('2d');/* a stage in space cannot be read: it says what stands on it */if(!g)return false;const d=g.getImageData(0,0,c.width,c.height).data;for(let i=3;i<d.length;i+=164)if(d[i]>40)return false;return true}).map(c=>c.id||c.dataset.o||c.dataset.room||c.dataset.hero||'canvas').slice(0,4).join()`;
const frames = `new Promise(r=>{const L=[];let a=performance.now(),n=0;(function f(t){const b=performance.now();L.push(b-a);a=b;++n<60?requestAnimationFrame(f):r([Math.max(...L.slice(2)).toFixed(0),(L.slice(2).reduce((x,y)=>x+y)/L.slice(2).length).toFixed(1)])})()})`;
/* a few tabs at a time: enough to be quick, few enough not to slow each other down */
const pool = async (jobs, n) => { const L = [...jobs]; await Promise.all(Array.from({ length: n }, async () => { while (L.length) await L.shift()(); })); }, jobs = [];
for (const [k, size] of Object.entries(SIZES)) for (const dark of k === 'tablet' ? [false] : [false, true]) {
  const n = `${k}-${dark ? 'dark' : 'light'}`, o = { ...size, dark };
  jobs.push(() => run(n, o, 'experiences.html', async t => { if (shots) await t.shot(n + '-rooms-0'); await t.js(`scrollTo({top:innerHeight,behavior:'instant'})`); await sleep(2400); if (shots) await t.shot(n + '-rooms-1'); }, 2600));
  jobs.push(() => run(n, o, 'problems.html', async t => {
    if (shots) await t.shot(n + '-list-0'); await t.js(`document.querySelector('#all').scrollIntoView({behavior:'instant'})`); await sleep(500); if (shots) await t.shot(n + '-list-1'); const where = `[document.querySelector('.bar').getBoundingClientRect().top,document.querySelector('#results').getBoundingClientRect().top,scrollY].map(Math.round).join()`, a = await t.js(where);
    for (const q of ['g', 'gr', 'graph', 'graphzz', '', 'erdos', '']) { await t.js(`q.value='${q}';q.dispatchEvent(new Event('input'))`); await sleep(120); const b = await t.js(where); if (a !== b) say(n, `typing "${q}" moves the page`, a, '->', b); } await sleep(700);
    const cut = await t.js(`[...document.querySelectorAll('.card .t')].filter(e=>e.offsetHeight>parseFloat(getComputedStyle(e).minHeight)+1).length`); if (cut) say(n, cut, 'questions are taller than their space'); if (k === 'phone') { await t.js(`document.querySelector('#more').scrollIntoView({block:'center',behavior:'instant'})`); await sleep(200); if (await t.js(`document.querySelector('#play').offsetHeight`)) say(n, 'the filters are open before anybody asks'); await click(t, '#more'); await sleep(300); if (!await t.js(`document.querySelector('#play').offsetHeight`)) say(n, 'the filters do not open'); } for (let i = 0; i < 6; i++) { await t.js(`document.querySelectorAll('.drop>button')[${i}].click()`); await sleep(450); const r = await t.js(`(()=>{const r=document.querySelectorAll('.panel-d')[${i}].getBoundingClientRect();return [r.left,innerWidth-r.right,r.bottom-innerHeight].map(Math.round)})()`); if (r[0] < 0 || r[1] < 0 || (r[2] > 0 && k === 'desktop')) say(n, 'menu', i, 'leaves the window', r.join()); if (shots && i === 2) await t.shot(n + '-list-menu'); } await t.js(`document.querySelector('h1').dispatchEvent(new PointerEvent('pointerdown',{bubbles:true}))`); }));
  jobs.push(() => run(n, o, 'p/oneill_spiro_s3.html', async t => { if (shots) await t.shot(n + '-page-0'); await t.js(`document.querySelector('.body').scrollIntoView({behavior:'instant'})`); await sleep(400); if (shots) await t.shot(n + '-page-1'); await t.js(`document.querySelector('.more').scrollIntoView({behavior:'instant'})`); await sleep(700); if (shots) await t.shot(n + '-page-2'); }, 2200));
}
if (!only || only === 'pages') for (const size of ['desktop', 'phone', 'narrow']) { const F = readdirSync(join(SITE, 'p')); for (let q = 0; q < 3; q++) jobs.push(async () => { const t = await tab(SIZES[size] || NARROW); for (const f of F.filter((_, i) => i % 3 === q)) { t.errors.length = 0; await t.go('p/' + f, 120); const o = await t.js(WIDE), c = (await t.js('__cls')).filter(x => x[0] > .0005); if (o.length) say(size, f, 'leaves the page:', o.join('; ')); /* the letters of formulas are wider in other systems */ if (size === 'narrow' && !o.length) { await t.js(`{const s=document.createElement('style');s.textContent='math{font-size:1.22em!important}';document.head.append(s)}`); const m = await t.js(WIDE); if (m.length) say(size, f, 'with wider formulas leaves the page:', m.join('; ')); } if (c.length) say(size, f, 'layout shifts', JSON.stringify(c.slice(0, 3))); if (t.errors.length) say(size, f, t.errors[0]); } await t.close(); }); }
if (!only || only === 'narrow') for (const [w, h] of [[390, 844], [360, 640], [812, 375], [700, 900], [1280, 620], [1440, 720], [1440, 900], [2560, 1300]]) jobs.push(async () => { /* rule: over: no words lie over a drawing or over the bar, wherever the page is */
  const t = await tab({ w, h, touch: w < 1000, scale: 1 }); for (const p of ['experiences.html']) { await t.go(p, 700); const o = await t.js(`(()=>{const R=e=>e.getBoundingClientRect(),N=[...document.querySelectorAll('.brand,.dice,.beta,.nav .tray')].filter(e=>+getComputedStyle(e).opacity>.1).map(e=>[e.className,R(e)]),T=[...document.querySelectorAll('main .tag,main h1,main .disc')].slice(0,3).map(e=>[e.className||'h1',R(e)]);return N.flatMap(([n,a])=>T.filter(([,b])=>a.left<b.right-1&&b.left<a.right-1&&a.top<b.bottom-1&&b.top<a.bottom-1).filter(([m,b])=>{if(m[0]!=='d')return true;/* a disc is round */const r=b.width/2,x=b.left+r,y=b.top+r,u=Math.max(a.left,Math.min(x,a.right)),v=Math.max(a.top,Math.min(y,a.bottom));return Math.hypot(u-x,v-y)<r-1}).map(([m])=>n+' over '+m))})()`); if (o.length) say(w + ' × ' + h, p, o.join('; ')); }
  await t.close(); });
/* without a graphics card, as on GitHub, the processor draws every page: fewer at once */
const SOFT = /swiftshader/.test(process.env.FLAGS || '');
/* what a visitor does: keys, dragging, touch, going back, less motion, no 3D */
const use = (name, size, page, fn, flags) => { if (!only || only === 'use' && !name.startsWith('translated') || only === 'pages' && name.startsWith('model ') || only === name || only === name.split(' ')[0] && only === 'translated') jobs.push(async () => { const t = await tab(size); try { await t.go(page, 1000); for (let i = 0; i < 20 && await t.js(EMPTY); i++) await sleep(200); await sleep(400); await fn(t, (ok, what) => { if (!ok) say(name + ':', what); }); } catch (e) { say(name + ':', e.message); } if (t.errors.length) say(name + ':', [...new Set(t.errors)].slice(0, 3).join(' | ')); await t.close(); }); };
use('list keys', SIZES.desktop, 'problems.html', async (t, ok) => {
  await key(t, '/', 'Slash'); ok(await t.js(`document.activeElement.id==='q'`), 'the / key does not reach the search'); for (const c of 'graph') await key(t, c); await sleep(700); const few = +(await text(t, '#count')).match(/\d+/)?.[0]; ok(few > 0 && few < await t.js(`document.querySelectorAll('.card').length`) / 2, `searching "graph" leaves ${few}`);
  ok((await t.js('location.search')).includes('graph'), 'the address does not keep the search'); await t.js(`document.querySelector('.drop>button').focus()`); await key(t, 'Enter'); await sleep(300); ok(await t.js(`document.querySelector('.drop>button').getAttribute('aria-expanded')==='true'`), 'Enter does not open a menu');
  await key(t, 'ArrowDown'); ok(await t.js(`!!document.activeElement.closest('.panel-d')`), 'arrows do not enter the menu'); await key(t, 'Escape'); await sleep(200); ok(await t.js(`document.querySelector('.drop>button').getAttribute('aria-expanded')==='false'&&document.activeElement===document.querySelector('.drop>button')`), 'Escape does not close the menu and return');
});
use('menus', SIZES.desktop, 'problems.html', async (t, ok) => { for (let i = 0; i < 6; i++) { await t.js(`scrollTo({top:0,behavior:'instant'})`); await sleep(150); await t.js(`document.querySelectorAll('.drop>button')[${i}].click()`); await sleep(900); const r = await t.js(`(()=>{const p=document.querySelectorAll('.panel-d')[${i}].getBoundingClientRect();return [p.left,innerWidth-p.right,innerHeight-p.bottom].map(Math.round)})()`); ok(Math.min(...r) >= 0, `menu ${i} opened from the top of the page is cut: ${r}`); } await t.js(`document.querySelector('.drop.who .opt').click()`); await sleep(600); const g = await t.js(`(()=>{const b=document.querySelector('.drop.who>button').getBoundingClientRect(),n=document.querySelector('.drop.who .n').getBoundingClientRect();return Math.abs(n.right-b.right)})()`); ok(g < 12, 'the badge is away from its button'); });
use('list back', SIZES.desktop, 'problems.html?q=erdos', async (t, ok) => { const n = await t.js(`document.querySelectorAll('.card:not([hidden])').length`); ok(n > 0 && n < await t.js(`document.querySelectorAll('.card').length`), `the address gives ${n} cards`); ok(await t.js(`q.value==='erdos'`), 'the search box is empty after opening an address'); await t.js(`document.querySelector('.card:not([hidden])').click()`); await sleep(1800); ok((await t.js('location.pathname')).includes('/p/'), 'a card does not open'); await t.js('history.back()'); await sleep(1500); ok(await t.js(`document.querySelectorAll('.card:not([hidden])').length`) === n, 'going back forgets the search'); });
use('search', SIZES.desktop, 'problems.html', async (t, ok) => { const see = `[...document.querySelectorAll('.card:not([hidden])')].map(c=>c.dataset.s)`, ask = async s => { await t.js(`(()=>{q.focus();q.value=${JSON.stringify(s)};q.dispatchEvent(new Event('input'))})()`); await sleep(700); return t.js(see); };
  let L = await ask('ackermans'); ok(L.includes('hardy_finite_interval'), 'an author of earlier work is not found: ' + L.slice(0, 3)); ok(/^[A-Z][a-z]+( [a-z]+)*: .*Ackermans/.test(await t.js(`document.querySelector('.card:not([hidden]) .by').textContent`)), 'the card does not say why it is there'); ok(await t.js(`[...CSS.highlights.get('found')].some(r=>/ackermans/i.test(r.toString()))`), 'the words that were found are not marked');
  ok((await text(t, '.drop.right button span')) === 'Best match', 'a search is not in order of relevance'); L = await ask('bolmarchic'); { const all = await t.js(`[...document.querySelectorAll('.card')].filter(c=>c.dataset.who.includes('Bolmarcich')).map(c=>c.dataset.s)`); ok(all.length > 1 && all.every(s => L.includes(s)) && (await text(t, '#count')).includes('Bolmarcich'), 'a slip of the pen is not forgiven'); } await key(t, 'Enter', 'Enter'); await sleep(300); ok(await t.js(`document.activeElement.classList.contains('card')`), 'Enter does not go to the first card');
  L = await ask('xyzzyq'); ok(!L.length && (await text(t, '#none p')).includes('xyzzyq'), 'a search without results does not say so'); L = await ask(''); ok(L.length === await t.js(`document.querySelectorAll('.card').length`) && !(await t.js(`document.querySelectorAll('.why').length`)) && (await text(t, '.drop.right button span')) === 'Oldest first', 'an empty search leaves traces'); });
use('experiences', SIZES.desktop, 'problems.html', async (t, ok) => { const n = `document.querySelectorAll('.card:not([hidden])').length`, all = await t.js(n), rooms = ROOMS.length; await click(t, '#play'); await sleep(700); ok(await t.js(n) === rooms, 'the filter of experiences shows ' + await t.js(n)); ok((await t.js('location.search')).includes('play=yes'), 'the filter of experiences is not in the address'); await click(t, '#play'); await sleep(700); ok(await t.js(n) === all, 'the filter of experiences does not come off'); });
use('door', { ...SIZES.desktop, own: true }, 'experiences.html', async (t, ok) => {
  await t.js(`document.querySelector('.brand').click()`); await sleep(500);
  ok(await t.js(`location.pathname.split('/').pop()`) === 'index.html', 'the name does not return home');
  const ways = await t.js(`[...document.querySelectorAll('main a')].map(a=>a.getAttribute('href'))`);
  ok(ways.includes('experiences.html') && ways.includes('problems.html') && ways.some(x=>x.endsWith('/REVIEW.md')) && ways.some(x=>x.endsWith('/CONTRIBUTING.md')), 'the front door has no complete navigation: ' + ways);
  /* each count is what its part of the list shows, together they are all, and one button is filled. rule: front-answer */
  const fates = await t.js(`[...document.querySelectorAll('.opening-fates a')].map(a=>[a.getAttribute('href'),+a.querySelector('.num').textContent])`), all = +(await t.js(`document.querySelector('.opening-kicker .num').textContent`));
  ok(fates.length === 3 && fates.reduce((a, [, n]) => a + n, 0) === all, 'the counts of the front door do not add up: ' + fates + ' of ' + all);
  ok(await t.js(`[...document.querySelectorAll('main .btn:not(.line)')].map(e=>e.getAttribute('href')).join()`) === 'experiences.html', 'the filled button of the front door is not the way to the experiences');
  for (const [to, n] of fates) { await t.go(to, 500); const k = await t.js(`document.querySelectorAll('.card:not([hidden])').length`); ok(k === n, `${to} shows ${k} problems, and the front door says ${n}`); }
  await t.go('index.html', 300);
  for (const [w, h] of [[2560, 1300], [1440, 860], [1024, 700], [768, 1024], [390, 844], [320, 568], [844, 390]]) {
    await t.S('Emulation.setDeviceMetricsOverride', { width: w, height: h, deviceScaleFactor: 1, mobile: false }); await sleep(250);
    const [a,b,c,show] = await t.js(`(()=>{const L=['.nav','main h1','main .row'].map(s=>{const r=document.querySelector(s).getBoundingClientRect();return [r.top,r.bottom]});const f=document.querySelector('#field');return [...L,!!f&&f.width>0&&f.height>0]})()`);
    ok(a[1]<=b[0]+1&&b[1]<=c[0]+1&&c[1]<=h+1&&show, `the front door does not fit in ${w} by ${h}: ${JSON.stringify([a,b,c,show])}`);
    const wide = await t.js(WIDE); ok(!wide.length, `the front door leaves its bounds at ${w}: ${wide}`);
  }
});
use('legacy proof filter', { ...SIZES.desktop, own: true }, 'problems.html?level=Fully+in+Lean', async (t, ok) => {
  const values = await t.js(`[...document.querySelectorAll('.card:not([hidden])')].map(c=>c.dataset.level)`);
  ok(values.length > 0 && values.every(v => v === 'Headline in Lean'), 'legacy proof URL did not map to the corrected headline scope');
});
use('name filter', { ...SIZES.desktop, own: true }, 'problems.html', async (t, ok) => {
  await t.js(`document.querySelector('.drop.who>button').focus()`); await key(t,'Enter'); await sleep(300);
  ok(await t.js(`document.activeElement.matches('.who-search')`),'name filter is not keyboard reachable');
  await t.js(`(()=>{const q=document.querySelector('.who-search');q.value='erdos';q.dispatchEvent(new Event('input'))})()`);
  const names = await t.js(`[...document.querySelectorAll('.who-options .opt:not([hidden])')].map(x=>x.firstElementChild.textContent)`);
  ok(names.length>0&&names.every(s=>s.normalize('NFD').replace(/\p{M}/gu,'').toLowerCase().includes('erdos')),'filter fails to narrow names: '+names);
  await key(t,'ArrowDown'); ok(await t.js(`document.activeElement.matches('.who-options .opt:not([hidden])')`),'arrow does not reach a filtered name');
  await key(t,'Enter'); await sleep(300);
  ok(await t.js(`location.search.includes('who=')`),'choosing a filtered name does not update catalogue');
  await key(t,'Escape'); ok(await t.js(`document.activeElement.matches('.drop.who>button')`),'escape does not return to name control');
  ok(await t.js(`!document.querySelector('[data-words]')`),'duplicate raw search metadata still present');
});
/* the object of a problem: a picture until somebody reaches for it, then the same thing in 3D, which turns */
use('object', SIZES.desktop, 'p/haar_induced_cycles.html', async (t, ok) => {
  const lib = `(()=>[...document.scripts].some(s=>s.src.includes('solid')))()`, [x, y, w, h] = await box(t, '.model-control'), at = (type, a, b, o) => t.S('Input.dispatchMouseEvent', { type, x: x + w * a, y: y + h * b, ...o }), shot = async () => (await t.S('Page.captureScreenshot', { format: 'png' })).data; await sleep(500); ok(!await t.js(lib), 'the 3D code is loaded before anybody asks for it');
  await t.js(`scrollTo({top:900,behavior:'instant'})`); await t.js(`scrollTo({top:0,behavior:'instant'})`); await sleep(200); const a = await shot(); await at('mousePressed', .5, .5, { button:'left', buttons:1, clickCount:1 }); await at('mouseReleased', .5, .5, { button:'left', clickCount:1 }); await sleep(1500); ok(await t.js(`document.querySelector('.obj').classList.contains('live')`), 'the object does not come alive');
  const diff = (a, b) => t.js(`(async()=>{const [p,q]=await Promise.all(${JSON.stringify([a, b])}.map(async x=>{const m=new Image;m.src='data:image/png;base64,'+x;await m.decode();const c=document.createElement('canvas');c.width=m.width;c.height=m.height;const g=c.getContext('2d');g.drawImage(m,0,0);return g.getImageData(0,0,m.width,m.height).data}));let s=0;for(let i=0;i<p.length;i++)s+=Math.abs(p[i]-q[i]);return s/p.length})()`), b = await shot(), d = await diff(a, b); ok(d < .6, 'the picture and the object differ by ' + d);
  await at('mouseMoved', .7, .5); await at('mousePressed', .7, .5, { button: 'left', clickCount: 1 }); for (let i = 1; i < 8; i++) await at('mouseMoved', .7 + i * .03, .5, { button: 'left', buttons: 1 }); await at('mouseReleased', .91, .5, { button: 'left' }); await sleep(900); ok(await diff(b, await shot()) > 1, 'dragging does not turn the object');
});
/* The model lives beside/below the copy. A real text drag must select title
   text without loading WebGL. Only the cropped drawing can accept a turn. */
for (const size of [SIZES.desktop, SIZES.tablet, SIZES.phone, NARROW]) use('model input', size, 'p/haar_induced_cycles.html', async (t, ok) => {
  const title = await t.js(`(()=>{const n=document.querySelector('h1').firstChild,r=document.createRange();r.setStart(n,0);r.setEnd(n,5);const b=r.getBoundingClientRect();return [b.left,b.right,b.top+b.height/2,n.data.slice(0,5)]})()`);
  const [left,right,y,word] = title;
  ok(await t.js(`document.elementFromPoint(${left+1},${y}).closest('h1')!==null`), 'the drawing intercepts the heading');
  await drag(t, [[left+.1,y], [right,y]]);
  ok(await t.js('getSelection().toString()') === word, 'dragging on the heading cannot select its text');
  ok(!await t.js(`!!document.querySelector('.obj canvas,script[src*="solid.js"]')`), 'selecting the title loads 3D');
  await t.js(`document.querySelector('.model-control').scrollIntoView({block:'center',behavior:'instant'})`);
  const frame = await box(t,'.obj'), art = await box(t,'.model-control'), picture = await box(t,'.obj .light');
  ok(art.every((v,i)=>Math.abs(v-picture[i])<1), 'the control is not the size of the picture');
  ok(art[2]>0 && art[3]>0 && art[2]*art[3] < frame[2]*frame[3], 'the entire frame is interactive');
  ok(await t.js(`!document.elementFromPoint(${frame[0]+2},${frame[1]+2})?.closest('.model-control')`),'blank space receives model input');
  ok(await t.js(`document.elementFromPoint(${art[0]+art[2]/2},${art[1]+art[3]/2})?.matches('.model-control')`),'the picture cannot receive input');
  ok(await t.js(`(()=>{const h=document.getElementById('object-help'),o=document.querySelector('.model-control');return !h.getClientRects().length&&/arrow/i.test(h.textContent)&&o.getAttribute('aria-describedby')===h.id&&document.getElementById(o.getAttribute('aria-labelledby')).textContent.trim().length>0})()`),'keyboard description is missing or visible');
  await t.js(`document.querySelector('.model-control').focus()`);
  ok(await t.js(`document.activeElement.matches('.model-control')&&getComputedStyle(document.activeElement).outlineStyle==='none'`), 'the model cannot be focused without a focus ring');
  await key(t,'ArrowRight'); ok(await t.js(`document.activeElement.matches('.model-control')`),'arrow input drops model focus');
});
use('model loading', { ...SIZES.desktop, own:true }, 'p/haar_induced_cycles.html', async (t, ok) => {
  const page = 'p/haar_induced_cycles.html', resources = String.raw`performance.getEntriesByType('resource').filter(e=>/assets\/(solid\.js|models\/[^/?]+\.js)(\?|$)/.test(e.name)).map(e=>e.name)`;
  ok(!(await t.js(resources)).length, '3D code requests on an untouched picture');
  await t.js(`document.querySelector('.model-control').focus()`);
  await Promise.all(['ArrowLeft','ArrowUp','ArrowRight'].map(k=>key(t,k)));
  for (let i=0;i<80&&!await t.js(`document.querySelector('.obj').matches('.live,.fixed')`);i++) await sleep(100);
  const loaded = await t.js(resources), names = loaded.map(s=>new URL(s).pathname.split('/').slice(-2).join('/'));
  ok(loaded.length===0||JSON.stringify(names)==='["assets/solid.js"]'||JSON.stringify(names)==='["assets/solid.js","models/core.js","models/haar_induced_cycles.js"]', 'loading restarted, loaded other definitions or broke order: '+names);
  await t.S('Page.addScriptToEvaluateOnNewDocument',{source:`const get=HTMLCanvasElement.prototype.getContext;HTMLCanvasElement.prototype.getContext=function(k,...a){return /webgl/.test(k)?null:get.call(this,k,...a)}`});
  await t.go(page,300);
  await t.js(`document.querySelector('.model-control').focus()`);await key(t,'ArrowLeft');await sleep(200);
  ok(!(await t.js(resources)).length, 'a machine without WebGL downloaded drawing code');
  ok(await t.js(`document.querySelector('.obj.fixed .model-control[role=img]:not([tabindex])')!==null`),'no-WebGL fallback is not a still image');
  // Identify the actual script URLs on this page with JavaScript enabled.
  // Require completed resource loads and a successful fresh HTTP response,
  // so a broken reference cannot qualify as an intentionally blocked preload.
  const scripts = await t.js(`(async()=>{const urls=[...new Set([...document.scripts].map(s=>s.src).filter(Boolean))];return Promise.all(urls.map(async url=>{const loaded=performance.getEntriesByName(url,'resource').some(e=>e.responseEnd>0), response=await fetch(url,{cache:'no-store'});return {url,loaded,ok:response.ok,status:response.status}}))})()`);
  ok(scripts.length>0&&scripts.every(s=>s.loaded&&s.ok), 'a normal page does not load its scripts: '+JSON.stringify(scripts));
  const blocked = new Set(scripts.filter(s=>s.loaded&&s.ok).map(s=>' '+s.url));
  await t.S('Emulation.setScriptExecutionDisabled',{value:true});
  const earlier = t.errors.length;
  await t.go(page,300);
  ok(!(await t.js(resources)).length,'a page without scripts downloaded drawing code');
  ok(await t.js(`document.querySelector('.model-control[role=img]:not([tabindex])')!==null`),'a page without scripts claims interactive control');
  // The disabled-script CDP report has an empty errorText followed by
  // the exact URL. Keep every other network, HTTP or JavaScript error.
  const refused = t.errors.splice(earlier).filter(e=>!blocked.has(e));
  t.errors.push(...refused);
  await t.S('Emulation.setScriptExecutionDisabled',{value:false});
});
use('object keys', { ...SIZES.desktop, own: true }, 'p/haar_induced_cycles.html', async (t, ok) => {
  await t.js(`document.querySelector('.model-control').focus()`);
  ok(await t.js(`document.activeElement.matches('.model-control')&&!document.querySelector('.obj canvas')`),'keyboard focus itself loads the figure');
  await key(t,'ArrowLeft'); await sleep(1600);
  ok(await t.js(`document.querySelector('.obj.live,.obj.fixed')!==null`),'keyboard does not activate the figure');
  if (await t.js(`!!document.querySelector('.obj.live')`)) {
    const shot = async () => (await t.S('Page.captureScreenshot',{format:'png'})).data, a=await shot();
    await key(t,'ArrowRight'); await key(t,'ArrowUp'); await sleep(700);
    ok(a!==await shot(),'arrow keys do not turn the live object');
  } else ok(await t.js(`document.querySelector('#object-help').textContent.includes('Still picture')`),'fallback still claims rotation');
});
use('theme', SIZES.desktop, 'problems.html', async (t, ok) => { const bg = `getComputedStyle(document.body).backgroundColor`, a = await t.js(bg); await t.js(`document.querySelector('.theme [data-t=dark]').click()`); await sleep(900); const b = await t.js(bg); ok(a !== b, 'the theme does not change'); await t.go('p/haar_induced_cycles.html', 700); ok(await t.js(`document.documentElement.dataset.theme==='dark'`), 'the theme is forgotten on the next page'); await t.js(`localStorage.clear()`); });
/* a translator as the browsers have them: it answers late, writes where the old text was, and empties what is not for it, as Edge does.
   The same hand on the same page must leave the same words with it and without it */
const LATE = `addEventListener('DOMContentLoaded',()=>{const no=n=>(n.nodeType===1?n:n.parentElement)?.closest('[translate=no],canvas,script,style,svg,math'),at=new Set,
  look=p=>{if(!p||!p.isConnected||no(p)||at.has(p)||![...p.childNodes].some(n=>n.nodeType===3&&/[a-z]/i.test(n.data)&&n.data[0]!=='«'))return;at.add(p);
    const L=[...p.childNodes].map(n=>n.nodeType===3?(/\\S/.test(n.data)&&n.data[0]!=='«'?'«'+n.data+'»':n.data):n);queueMicrotask(()=>at.delete(p));
    setTimeout(()=>{p.replaceChildren(...L.map(n=>{if(typeof n!=='string'&&n.translate===false)n.textContent='';return n}))},150+Math.random()*350)},
  all=n=>{if(n.nodeType===3)return look(n.parentElement);if(n.nodeType!==1)return;look(n);n.querySelectorAll('*').forEach(look)};
  new MutationObserver(L=>L.forEach(m=>{if(m.type==='characterData')all(m.target);else{look(m.target);m.addedNodes.forEach(all)}})).observe(document.body,{subtree:true,childList:true,characterData:true});all(document.querySelector('main'))})`;
const HANDS = [
  ['problems.html', ['#count', '.card:not([hidden]) .by'], async t => { for (const q of ['g', 'gr', 'graph', 'hardy']) { await t.js(`q.value='${q}';q.dispatchEvent(new Event('input',{bubbles:true}))`); await sleep(40); } }]];
for (const [page, where, hand] of HANDS) use('translated ' + page, SIZES.desktop, 'experiences.html', async (t, ok) => {
  const words = async () => { await t.go(page, 700); await hand(t); await sleep(1500); const L = {}; for (const s of where) L[s] = await text(t, s); return L; }, bare = s => s.replace(/[«»]/g, ''); const plain = await words(); await t.S('Page.addScriptToEvaluateOnNewDocument', { source: LATE }); const late = await words();
  for (const s of where) ok(bare(late[s]) === plain[s], `with a translator ${s} says "${late[s]}" and not "${plain[s]}"`); ok(/«/.test(late[where[0]]), 'the translator of the test did nothing: ' + late[where[0]]); ok(await t.js(`[...document.querySelectorAll('math')].every(m=>m.firstElementChild.getAttribute('translate')==='no')`), 'a formula is not marked for translators');
});
use('no 3D', SIZES.desktop, 'experiences.html', async (t, ok) => { await t.S('Page.addScriptToEvaluateOnNewDocument', { source: `const g=HTMLCanvasElement.prototype.getContext;HTMLCanvasElement.prototype.getContext=function(k,...a){return /webgl/.test(k)?null:g.call(this,k,...a)}` }); for (const p of ['experiences.html', 'problems.html', 'p/haar_induced_cycles.html']) { await t.go(p, 700); if (t.errors.length) { ok(false, p + ' ' + t.errors[0]); t.errors.length = 0; } } });
await pool(jobs, SOFT ? 2 : 6); /* speed is measured alone, with nothing else running: scrolling through each page, then at rest */
const cpu = async () => { const L = (await send('SystemInfo.getProcessInfo')).processInfo; return Object.fromEntries(['GPU', 'renderer'].map(k => [k, L.filter(p => p.type === k).reduce((a, p) => a + p.cpuTime, 0)])); };
if (!only || only === 'speed') for (const [page, slow] of [['experiences.html', 1], ['problems.html', 1], ['problems.html', 4], ['p/pure_sparse_gapsets_growth.html', 1], ['p/zelinsky_anti_tau-proof.html', 1], ['p/zelinsky_anti_tau-proof.html', 4], ['p/balanced_beta_designs-proof.html', 1]].filter(x => !process.argv[4] || x[0].includes(process.argv[4]))) {
  const t = await tab(SIZES.desktop); if (slow > 1) await t.S('Emulation.setCPUThrottlingRate', { rate: slow }); await t.go(page, 1200);
  const a = await cpu(), T0 = Date.now(), f = await t.js(`new Promise(r=>{const L=[],H=document.documentElement.scrollHeight-innerHeight,D=7000,s=performance.now();let p=s;(function f(){const n=performance.now();L.push(n-p);p=n;scrollTo({top:H*(n-s)/D,behavior:'instant'});n-s<D?requestAnimationFrame(f):r([Math.max(...L),L.reduce((a,b)=>a+b)/L.length,L.filter(x=>x>34).length,L.length])})()})`), b = await cpu(), w = (Date.now() - T0) / 1000;
  const pct = k => ((b[k] - a[k]) / w * 100).toFixed(0) + '%'; let rest = '';
  if (slow === 1) { await t.js(`scrollTo({top:0,behavior:'instant'})`); await sleep(3500); const c = await cpu(); await sleep(2000); const d = await cpu(); rest = `; at rest at the top: page ${((d.renderer - c.renderer) * 50).toFixed(0)}%, graphics ${((d.GPU - c.GPU) * 50).toFixed(0)}%`; }
  console.log(`${page}${slow > 1 ? ' on a machine ' + slow + ' times slower' : ''}: mean ${f[1].toFixed(1)} ms, worst ${f[0].toFixed(0)} ms, ${f[2]} of ${f[3]} frames late; processor: page ${pct('renderer')}, graphics ${pct('GPU')}${rest}`);
  const blank = await t.js(EMPTY); if (blank || t.errors.length) say(page, 'does not draw:', blank, t.errors.join(' | ')); if (slow === 1 && (f[1] > 18 || f[2] > 6)) say(page, 'is not smooth'); await t.close();
}
console.log(bad ? bad + ' problems' : 'All pages pass'); done(bad ? 1 : 0);
