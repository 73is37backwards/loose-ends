/* node site/tests/stage.mjs : the experience, a stage of its own. Every scene comes with its words inside the window, at rest the machine is not drawn
   every time, and without a graphics card the page says so and leads to the problem. Needs a graphics card and a server; test.py starts one. rule: stage-own */
import { STAGE, done, sleep, tab } from './chrome.mjs';
let bad = 0; const say = (...x) => { bad++; console.log('  PROBLEM', ...x); }, page = STAGE[0];
const until = async (t, js, ms = 8000) => { for (const end = Date.now() + ms; Date.now() < end; await sleep(50)) if (await t.js(js)) return true; return false; };

const t = await tab({ w: 1440, h: 860, own: true }); await t.go(page, 500);
if (!await until(t, `!!window.__thread&&!!document.querySelector('#stage[data-ready]')`)) { say(page, 'does not start', t.errors.join(' | ')); done(1); }
const scenes = await t.js(`__thread.SCENES.map(s=>({id:s.id,bare:!!s.bare}))`);
for (const [w, h] of [[1440, 860], [1280, 640]]) {
  await t.S('Emulation.setDeviceMetricsOverride', { width: w, height: h, deviceScaleFactor: 1, mobile: false }); await sleep(300);
  for (const { id, bare } of scenes) {
    const at = `${id} at ${w}x${h}:`, now = await t.js(`(()=>{__thread.go('${id}');__thread.still(3);return __thread.state.id})()`); if (now !== id) { say(at, 'the stage is in', now); continue; }
    if (bare) continue;      /* a film, without words */
    if (!await until(t, `(()=>{const s=__thread.SCENES.find(s=>s.id==='${id}'),plain=x=>x.replace(/\\s+/g,' ').trim(),is=(e,x)=>!!e&&plain(e.textContent)===plain(x);return is(document.querySelector('#say h1'),s.title)&&(is(document.querySelector('#say p'),s.text)||!!s.free&&!!document.querySelector('#say p')?.textContent)})()`, 3000)) { say(at, 'its words do not come'); continue; }
    await sleep(100); const r = await t.js(`(()=>{const r=document.querySelector('#say p').getBoundingClientRect();return [r.left,r.top,r.right,r.bottom].map(Math.round)})()`);
    if (r[0] < 0 || r[1] < 0 || r[2] > w || r[3] > h) say(at, 'the text leaves the window', r);
  }
}
/* the water and the breath of the eye go on: the machine is drawn every second time. By a clock of its own, sixty steps a second, because a browser that saves battery makes thirty */
await t.S('Emulation.setDeviceMetricsOverride', { width: 1440, height: 860, deviceScaleFactor: 1, mobile: false });
await t.js(`(()=>{window.__raf=[];window.__t=performance.now();window.requestAnimationFrame=f=>(__raf.push(f),1);const P=WebGL2RenderingContext.prototype,f=P.drawElements;window.__drawn=0;P.drawElements=function(...a){__drawn=1;return f.apply(this,a)};window.__step=n=>{let k=0;for(let i=0;i<n;i++){__drawn=0;__t+=1000/60;const L=__raf;__raf=[];for(const f of L)f(__t);k+=__drawn}return k}})()`); await sleep(300);
await t.js(`(__thread.go('wind'),__thread.still(6),__step(200))`); const frames = 60, drawn = await t.js(`__step(${frames})`);
if (!drawn || drawn > frames * 2 / 3) say('at rest the machine is drawn', drawn, 'times in', frames, 'frames');
/* a sign shows a gesture until it has been made: gone while the hand is at work, gone after it, and gone in the scenes that ask for the same. By the same clock. rule: signs */
const sign = () => t.js(`(()=>{const T=__thread.view.live.at(-1);return !T||!T.lead||T.going||T.w<T.total*.98?0:T.li*(1-T.lo)*(1-(T.hush||0))})()`), place = e => t.js(`(()=>{const T=__thread,p=T.px(${e});return[p[0],p[1]]})()`), mouse = (type, p, buttons) => t.S('Input.dispatchMouseEvent', { type, x: p[0], y: p[1], button: 'left', buttons, clickCount: 1 });
for (const [id, a, b, on, later] of [['paint', .40, .46, 'T.ring(#,.885,.134)', 'duel'], ['slide', 360 / 840, 300 / 840, 'T.ring(T.here(#),1.2,.27)', 'never']]) {
  await t.js(`(__thread.go('${id}'),__step(420))`); if (await sign() < .8) say(id, 'does not show what to do', await sign());
  await mouse('mousePressed', await place(on.replace('#', a)), 1); for (let i = 1; i <= 8; i++) { await mouse('mouseMoved', await place(on.replace('#', a + (b - a) * i / 8)), 1); await t.js('__step(3)'); } await t.js('__step(40)'); if (await sign() > .1) say(id, 'the sign stays under the hand');
  await mouse('mouseReleased', await place(on.replace('#', b)), 0); await mouse('mouseMoved', [150, 800], 0); await t.js('__step(20)'); if (await sign() > .1) say(id, 'the sign stays when the gesture is known');
  await t.js(`(__thread.go('${later}'),__step(420))`); if (await sign() > .1) say(later, 'asks again for what is known');
}
/* where the disc can be painted it turns by itself, stops under the hand, waits a moment and turns again. rule: turning. In the challenge, whoever paints two halves, badly, is shown the answer. rule: way-out */
{ const of = e => t.js(`(()=>{const T=__thread,S=T.state;return ${e}})()`), step = n => t.js(`__step(${n})`), turned = async n => { const x = await of('S.x'); await step(n); return await of('S.x') - x; };
  const spot = p => place(`T.ring(T.here(T.state.x+${p}),.885,.134)`); for (const id of ['paint', 'free', 'duel']) { await t.js(`__thread.go('${id}')`); await step(200); const free = await turned(60); await mouse('mousePressed', await spot(.1), 1); await step(40); const under = await turned(30); await mouse('mouseReleased', await spot(.1), 0); const after = await turned(40); await step(120); const again = await turned(60); if (!(free > .03 && Math.abs(under) < .002 && Math.abs(after) < .002 && again > .03)) say(id, 'the disc turns by itself, under the hand, just after and later:', [free, under, after, again].map(v => v.toFixed(3)).join()); }
  await t.js(`__thread.go('duel')`); await step(200); for (const from of [0, .5]) { /* a place of this half with the colour that has to go */ const c = from ? 0 : 1, q = await of(`[...Array(40).keys()].map(i=>${from}+.02+i*.01).find(p=>window.Disc.col(T.paintedNow(),p)===${c})`); if (q === undefined) continue;
    await mouse('mouseMoved', await spot(q), 0); await mouse('mousePressed', await spot(q), 1); await step(40); for (const to of [from + .02, from + .32]) { const now = to === from + .02 ? q : from + .02, n = Math.max(1, Math.ceil(Math.abs(to - now) / .03)); for (let i = 1; i <= n; i++) { await mouse('mouseMoved', await spot(now + (to - now) * i / n), 1); await step(2); } } await step(4); await mouse('mouseReleased', await spot(from + .32), 0); if (!from) { await step(6); if (await of('S.end')) say('duel: over after one half'); } }
  const left = await of('S.sum'); await step(200); if (!(left > .02 && left < .1)) say('duel: the hand should come near, not more nor less:', left); if (!await of('S.end&&S.sum<1e-6&&S.cuts===2')) say('duel: who comes near is not shown the answer', await of('[S.end,S.sum,S.cuts]')); if (!await of('S.pearls[S.duel]')) say('duel: no pearl'); if (await of(`T.SCENES.find(s=>s.id==='duel').line()`) !== 'near') say('duel: it does not say who finished the disc'); }
const error = await t.js(`__thread.E.gl.getError()`); if (error) say('the graphics card reports', error);
if (t.errors.length) say(page, t.errors.slice(0, 3).join(' | ')); await t.close();

const u = await tab({ own: true }); await u.S('Page.addScriptToEvaluateOnNewDocument', { source: `const g=HTMLCanvasElement.prototype.getContext;HTMLCanvasElement.prototype.getContext=function(k,...a){return k==='webgl2'?null:g.call(this,k,...a)}` });
await u.go(page, 500); if (!await until(u, `!!document.querySelector('#stage[data-ready]')`)) say('without a graphics card the page does not finish');
if (!await u.js(`(()=>{const e=document.querySelector('#bare');return !!e&&e.getClientRects().length>0&&!!e.querySelector('a[href]')})()`)) say('without a graphics card nothing is said');
else if (!await u.js(`fetch(document.querySelector('#bare a').href).then(r=>r.ok)`)) say('without a graphics card the link leads nowhere');
if (u.errors.length) say('without a graphics card', u.errors[0]); await u.close();
console.log(bad ? bad + ' problems' : `The stage holds: ${scenes.length} scenes, at rest ${drawn} of ${frames} frames drawn`); done(bad ? 1 : 0);
