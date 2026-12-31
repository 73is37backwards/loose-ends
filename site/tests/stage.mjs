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
const error = await t.js(`__thread.E.gl.getError()`); if (error) say('the graphics card reports', error);
if (t.errors.length) say(page, t.errors.slice(0, 3).join(' | ')); await t.close();

const u = await tab({ own: true }); await u.S('Page.addScriptToEvaluateOnNewDocument', { source: `const g=HTMLCanvasElement.prototype.getContext;HTMLCanvasElement.prototype.getContext=function(k,...a){return k==='webgl2'?null:g.call(this,k,...a)}` });
await u.go(page, 500); if (!await until(u, `!!document.querySelector('#stage[data-ready]')`)) say('without a graphics card the page does not finish');
if (!await u.js(`(()=>{const e=document.querySelector('#bare');return !!e&&e.getClientRects().length>0&&!!e.querySelector('a[href]')})()`)) say('without a graphics card nothing is said');
else if (!await u.js(`fetch(document.querySelector('#bare a').href).then(r=>r.ok)`)) say('without a graphics card the link leads nowhere');
if (u.errors.length) say('without a graphics card', u.errors[0]); await u.close();
console.log(bad ? bad + ' problems' : `The stage holds: ${scenes.length} scenes, at rest ${drawn} of ${frames} frames drawn`); done(bad ? 1 : 0);
