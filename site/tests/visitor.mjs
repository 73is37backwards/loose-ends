/* node site/tests/visitor.mjs [seconds] [seed] [part of a name] : a restless visitor of the pages: random presses, drags, keys, scrolls, themes and sizes, and then
   the page must still be sound. The same seed gives the same visit. Needs a server; test.py starts one. rule: theme-colours */
import { WIDE, done, sleep, tab } from './chrome.mjs';
const secs = +process.argv[2] || 24, seed = +process.argv[3] || 7; let bad = 0; const CODE = { ArrowRight: 39, ArrowDown: 40, ArrowLeft: 37, ArrowUp: 38, Escape: 27, Tab: 9, Enter: 13, ' ': 32 };
const SOUND = `(()=>{const L=[],i=document.createElement('i');document.body.append(i);if(window.Flat)for(const k in Flat.P){i.style.color='var(--'+k+')';if(getComputedStyle(i).color!==Flat.P[k])L.push('the colour '+k)}i.remove();
for(const e of document.querySelectorAll('input'))if(e.value!==e.defaultValue)L.push('a field forgets '+(e.id||e.className));
for(const c of document.querySelectorAll('canvas:not(.glass)')){const r=c.getBoundingClientRect();if(!r.width||r.bottom<60||r.top>innerHeight-60||getComputedStyle(c).visibility==='hidden')continue;const g=c.getContext('2d'),d=g&&g.getImageData(0,0,c.width,c.height).data;if(!d)continue;let on=0;for(let k=3;k<d.length;k+=164)on+=d[k]>40;if(!on&&!c.classList.contains('onglass'))L.push('an empty drawing: '+(c.id||c.dataset.room))}
const q=document.querySelector('#cards');if(q){const v=q.querySelectorAll('.card:not([hidden])').length,N=q.querySelectorAll('.card').length,c=document.querySelector('#count').innerText;if(parseInt(c)!==v)L.push('the list has '+v+' and says '+c)}return [...new Set(L)]})()`;
const visit = async (page, o, name, k) => {
  let sd = seed + k * 101; const R = () => (sd = sd * 16807 % 2147483647) / 2147483647, pick = L => L[Math.floor(R() * L.length)]; const t = await tab({ own: true, ...o }), log = []; await t.go(page, 700); const T0 = Date.now(); let n = 0;
  await t.js(`document.addEventListener('click',e=>{if(e.target.closest('a[href]:not([href^="#"])'))e.preventDefault()},true)`); const m = (type, x, y, b) => t.S('Input.dispatchMouseEvent', { type, x, y, button: b ? 'left' : 'none', buttons: b ? 1 : 0, clickCount: 1 });
  while (Date.now() - T0 < secs * 1000) {
    n++; const a = R(), x = R() * o.w, y = R() * o.h;
    if (a < .3) { const L = await t.js(`[...document.querySelectorAll('button,.pin,a[href^="#"],input')].map(e=>e.getBoundingClientRect()).filter(r=>r.width&&r.top>0&&r.bottom<innerHeight).map(r=>[r.left+r.width/2,r.top+r.height/2])`); if (L.length) { const p = pick(L); log.push('press ' + p.map(Math.round)); await m('mouseMoved', ...p); await m('mousePressed', ...p, 1); await m('mouseReleased', ...p, 1); } }
    else if (a < .5) { log.push('drag'); await m('mousePressed', x, y, 1); for (let i = 0; i < 5; i++) await m('mouseMoved', x + i * 18 * (R() - .3), y + i * 14 * (R() - .5), 1); await m('mouseReleased', x, y, 1); }
    else if (a < .6) { log.push('move'); await m('mouseMoved', x, y); }
    else if (a < .85) { log.push('scroll'); await t.js(`scrollBy({top:${Math.round((R() - .42) * o.h * 1.4)},behavior:'instant'})`); }
    else if (a < .95) { const c = pick(Object.keys(CODE)); log.push('key ' + c); for (const type of ['keyDown', 'keyUp']) await t.S('Input.dispatchKeyEvent', { type, key: c, code: c === ' ' ? 'Space' : c, windowsVirtualKeyCode: CODE[c], text: type === 'keyDown' ? c === ' ' ? ' ' : c === 'Enter' ? '\r' : undefined : undefined }); }
    else if (a < .98) { log.push('theme'); await t.js(`document.querySelectorAll('.theme button')[${Math.floor(R() * 3)}].click()`); }
    else { log.push('size'); await t.S('Emulation.setDeviceMetricsOverride', { width: o.w - Math.floor(R() * 60), height: o.h, deviceScaleFactor: 2, mobile: false }); }
    if (R() < .3) await sleep(30); if (t.errors.length) break;
  }
  await m('mouseMoved', 3, o.h / 2); await sleep(2000); const L = []; /* a drawing out of sight does not move, so each one is looked at */ for (const s of ['#cards', '.climb', '#whole']) { if (!await t.js(`!!document.querySelector('${s}')`)) continue; await t.js(`document.querySelector('${s}').scrollIntoView({block:'center',behavior:'instant'})`); await sleep(1600); L.push(...await t.js(SOUND)); } if (!L.length) L.push(...await t.js(SOUND)); L.push( ...(await t.js(WIDE)).map(x => 'leaves the page: ' + x), ...new Set(t.errors));
  if (L.length) { bad++; console.log('  PROBLEM', name, 'seed', seed, 'after', n, 'steps, the last ones', log.slice(-5).join(', ') + ':', [...new Set(L)].slice(0, 5).join(' | ')); } else console.log(name + ':', n, 'steps, and it is sound'); await t.close();
};
const D = { w: 1440, h: 900 }, L = [['problems.html', { w: 1300, h: 800 }, 'the list'], ['p/hardy_finite_interval.html', D, 'a problem'], ['p/erdos_0835-proof.html', D, 'a proof'], ['p/zelinsky_anti_tau-proof.html', { ...D, dark: true }, 'a small proof'], ['index.html', D, 'the front door'], ['experiences.html', { ...D, dark: true }, 'the experiences']].filter(x => !process.argv[4] || x[2].includes(process.argv[4]));
let k = 0; await Promise.all(Array.from({ length: 5 }, async () => { while (k < L.length) { const i = k++; await visit(...L[i], i); } })); console.log(bad ? bad + ' pages did not stand it' : 'Every page stood it'); done(bad ? 1 : 0);
