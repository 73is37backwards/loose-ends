/* node site/tests/looks.mjs folder : a photograph of every screen, still and always the same, for looks.py to compare. Needs a server; test.py starts one. */
import { mkdirSync, readdirSync, writeFileSync } from 'node:fs'; import { join } from 'node:path'; import { ROOMS, SITE, done, out, sleep, tab } from './chrome.mjs';
mkdirSync(out.shots = process.argv[2], { recursive: true }); const only = process.argv[3];
const SIZES = { desktop: { w: 1440, h: 900 }, tablet: { w: 820, h: 1100 }, phone: { w: 390, h: 844, touch: true } };
/* the same chance in every visit, the note already read, and every picture loaded */
const STILL = `{let s=7;Math.random=()=>(s=s*16807%2147483647)/2147483647;try{sessionStorage.setItem('told',1)}catch{}}`;
const see = (s, block = 'center') => `document.querySelector(${JSON.stringify(s)}).scrollIntoView({block:'${block}',behavior:'instant'})`, press = s => `document.querySelector(${JSON.stringify(s)}).click()`, type = (s, v) => `{const e=document.querySelector('${s}');e.value=${JSON.stringify(v)};e.dispatchEvent(new Event('input',{bubbles:true}))}`;
/* each page with the states it can be in: a name and what brings it there from the one before */
const VIEWS = {
  'triangles.html': [['0', ''], ...[1, 2, 3, 4, 5, 6].map(i => ['' + i, `scrollTo({top:document.querySelectorAll('.step')[${i}].getBoundingClientRect().top+scrollY,behavior:'instant'})`]), ['more-points', type('#n', '60')], ['board', see('.game')], ['board-best', press('#show')], ['board-ten', press('#sizes [data-n="10"]')], ['board-three', `for(const i of [0,3,6])document.querySelectorAll('#bpins button')[i].click()`], ['table', see('.tbl')], ['end', see('.room.link', 'start')]],
  'circle.html': [['0', ''], ['why', see('#why')], ['wall', see('.wall')], ['wall-other', press('#hpins button')], ['lab', see('.lab')], ['told', see('.both')], ['lab-near', `for(let i=0;i<3;i++)${press('#zin')}`], ['lab-red', press('#pick button')], ['table', see('.tbl')], ['end', see('.room.link', 'start')]],
  'race.html': [['0', ''], ['631', type('#far', '700')], ['all', type('#far', '1000')], ['kinds', see('.kinds')], ['cells', see('.cells')], ['cells-gold', press('#where button:nth-of-type(2)')], ['cells-blue', press('#where button:nth-of-type(3)')], ['plot', see('#plot')], ['plot-far', type('#at', '930')], ['table', see('.tbl')], ['end', see('.room.link', 'start')]],
  '404.html': [['lost', '']],
  'experiences.html': ROOMS.map((e, i) => [e.page, `document.querySelectorAll('.room')[${i}].scrollIntoView({behavior:'instant'})`]),
  'problems.html': [['0', ''], ['list', see('#all', 'start')], ...['field', 'decade', 'who', 'level', 'author', 'origin', 'right'].map(k => ['menu-' + k, `{const m=document.querySelector('#more');if(m.offsetHeight&&m.getAttribute('aria-expanded')!=='true')m.click()};${press(`.drop.${k} button`)}`]), ['search', `${press('.drop.right button')};${type('#q', 'hardy')}`], ['nothing', type('#q', 'xyzzyq')], ['chosen', `${type('#q', '')};${press('#outcome [data-v=Refuted]')};${press('#play')}`]],
  'index.html': [['door', `document.documentElement.style.visibility='visible'`]],
  ...Object.fromEntries(['oneill_spiro_s3', 'hardy_finite_interval', 'erdos_0727', 'nathanson_binary_dense_comparison'].map(s => [`p/${s}.html`, [['0', ''], ['text', see('.body', 'start')], ['more', see('.more', 'end')]]]))
}, jobs = [];
/* a screen is photographed when it has stopped changing */
const still = async (t, name) => { const pic = async () => (await t.S('Page.captureScreenshot', { format: 'png' })).data; await sleep(350); let a = await pic(); for (let i = 0; i < 12; i++) { await sleep(200); const b = await pic(); if (a === b) break; a = b; if (i === 11) { console.log('  PROBLEM', name, 'never stops moving'); process.exitCode = 1; } } writeFileSync(join(out.shots, name + '.png'), Buffer.from(a, 'base64')); };
for (const [k, size] of Object.entries(SIZES)) for (const dark of [false, true]) for (const [page, L] of Object.entries(VIEWS)) if (!only || page.includes(only)) jobs.push(async () => {
  const t = await tab({ ...size, dark, calm: true, scale: 1, own: true }); await t.S('Page.addScriptToEvaluateOnNewDocument', { source: STILL });
  if (page === 'index.html') await t.S('Network.setBlockedURLs', { urls: ROOMS.map(e => `*/${e.page}.html`) }); t.errors.length = 0;
  await t.go(page, 900); await t.js(`document.fonts.ready.then(()=>1)`);
  for (const [name, js] of L) { if (js) await t.js(js + ';1'); await t.js(`(async()=>{for(const m of document.images){const r=m.getBoundingClientRect();if(r.bottom>-300&&r.top<innerHeight+300&&r.width){m.loading='eager';await m.decode().catch(()=>{})}}})()`); await still(t, `${page.replace(/^p\/|\.html$/g, '')}.${name}.${k}.${dark ? 'dark' : 'light'}`); }
  if (t.errors.length && page !== 'index.html') { console.log('  PROBLEM', page, t.errors[0]); process.exitCode = 1; } await t.close();
});
/* every problem from top to bottom, one window at a time, in one theme and size each, by turns */
const P = readdirSync(join(SITE, 'p')).sort(); if (!only || only === 'p/') for (let q = 0; q < 8; q++) jobs.push(async () => { const size = q % 4 < 2 ? SIZES.desktop : SIZES.phone, t = await tab({ ...size, dark: q % 2 > 0, calm: true, scale: 1 }); await t.S('Page.addScriptToEvaluateOnNewDocument', { source: STILL });
  for (const f of P.filter((_, i) => i % 8 === q)) { await t.go('p/' + f, 60); await t.js(`(async()=>{await document.fonts.ready;for(const m of document.images){m.loading='eager';if(getComputedStyle(m).display!=='none')await m.decode().catch(()=>{})}})()`); const H = await t.js(`document.documentElement.scrollHeight`); for (let y = 0, i = 0; y < H; y += size.h - 100, i++) { await t.js(`scrollTo({top:${y},behavior:'instant'})`); await sleep(100); await t.shot(`p-${f.slice(0, -5)}.${i}.${size === SIZES.phone ? 'phone' : 'desktop'}.${q % 2 ? 'dark' : 'light'}`, 'png'); } } await t.close(); });
let n = jobs.length; await Promise.all(Array.from({ length: 6 }, async () => { while (jobs.length) await jobs.shift()().catch(e => { console.log('  PROBLEM', e.message); process.exitCode = 1; }); })); console.log(n, 'visits'); done(process.exitCode || 0);
