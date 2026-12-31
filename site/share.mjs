/* node site/share.mjs folder [part of a name] : the picture that goes with a link when somebody shares it, 1200 by 630, one for each page.
   It is the first screen of the page itself, without what can only be pressed. publish.py calls it: the pictures are not kept in git. */
import { mkdirSync, readdirSync, writeFileSync } from 'node:fs'; import { join } from 'node:path'; import { ROOMS, SITE, done, sleep, tab } from './tests/chrome.mjs';
const [to, only = ''] = process.argv.slice(2); mkdirSync(join(to, 'p'), { recursive: true });
const LOOK = `.nav .tray,.row,.btn,.top figcaption,.skip,.say,.upto,.bar{display:none!important}*{scrollbar-width:none!important;caret-color:transparent!important}
.nav{position:absolute!important;inset:0 0 auto;z-index:9}.intro{padding-top:104px!important}.room{min-height:630px!important;height:630px}.room .txt{padding-block:0 64px!important}.room~.room{display:none!important}.brand{font-size:1.7rem!important}
.top{min-height:630px!important;height:630px;margin-top:0!important;padding-top:0!important}.top .txt{padding-block:92px 40px!important}.top h1{font-size:3.5rem!important}.top .formal{font-size:1.35rem!important}.top .tag{font-size:1.25rem!important}.obj{inset:40px 0 40px!important}`;
const L = [...['index', 'experiences', 'problems', ...ROOMS.map(e => e.page)].map(x => x + '.html'), ...readdirSync(join(SITE, 'p')).filter(f => f.endsWith('.html') && !f.endsWith('-proof.html') /* these go with the picture of their problem */).map(f => 'p/' + f)].filter(x => x.includes(only)); let bad = 0;
await Promise.all(Array.from({ length: 4 }, async () => { const t = await tab({ w: 1200, h: 630, scale: 1, calm: true }); await t.S('Emulation.setScrollbarsHidden', { hidden: true });
  while (L.length) { const p = L.shift(), k = ROOMS.findIndex(e => e.page + '.html' === p); /* an experience needs a graphics card, which the machine that publishes has not: its picture is the one that the list shows of it */ await t.go(k < 0 ? p : 'experiences.html', 60); if (k >= 0) await t.js(`(document.querySelectorAll('.room source').forEach(s=>{s.media='all'}),1)`); if (k > 0) await t.js(`(document.querySelectorAll('.room').forEach((r,i)=>{if(i!==${k})r.remove()}),1)`); await t.js(`(async()=>{const s=document.createElement('style');s.textContent=${JSON.stringify(LOOK)};document.head.append(s);dispatchEvent(new Event('resize'));await document.fonts.ready;await Promise.all([...document.images].filter(i=>i.offsetWidth&&i.getBoundingClientRect().top<630).map(i=>{i.loading='eager';return i.decode()}))})()`); await sleep(p.startsWith('p/') ? 80 : 1800);
    // Long question titles and the verification scope must both be visible.
    // Fit only the sharing photograph, not the live problem page. First use
    // spare spacing, then reduce the heading while keeping it at least 40px.
    const measure = `(()=>{const txt=document.querySelector('.top .txt');if(!txt)return null;
      const r=[...txt.children].filter(e=>e.offsetHeight).map(e=>e.getBoundingClientRect());return [Math.min(...r.map(x=>x.top)),Math.max(...r.map(x=>x.bottom))]})()`;
    const fits = b => !b || b[0] >= 80 && b[1] <= 610;
    let bounds = await t.js(measure);
    if (!fits(bounds)) {
      await t.js(`(()=>{const txt=document.querySelector('.top .txt');txt.style.setProperty('gap','12px','important');txt.style.setProperty('padding-block','84px 24px','important')})()`);
      await sleep(80); bounds = await t.js(measure);
      // Let Chrome lay out and paint a frame before measuring each candidate.
      for (let size = 54; size >= 40 && !fits(bounds); size -= 2) {
        await t.js(`document.querySelector('.top h1').style.setProperty('font-size','${size}px','important')`);
        await sleep(80); bounds = await t.js(measure);
      }
    }
    if (!fits(bounds)) { bad++; console.log('  PROBLEM',p,'the words do not fit in the picture',bounds); }
    const { data } = await t.S('Page.captureScreenshot', { format: 'jpeg', quality: 84 }); writeFileSync(join(to, p.replace(/html$/, 'jpg')), Buffer.from(data, 'base64')); if (t.errors.length) { bad++; console.log('  PROBLEM', p, t.errors.splice(0)[0]); } } await t.close(); }));
console.log(bad ? bad + ' problems' : 'the pictures for sharing are made'); done(bad ? 1 : 0);
