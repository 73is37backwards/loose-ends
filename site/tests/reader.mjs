/* Exact evidence, geometry and keyboard access in every generated viewer. */
import assert from 'node:assert/strict';
import { readFileSync, readdirSync } from 'node:fs';
import { SITE, done, key, sleep, tab } from './chrome.mjs';
import { join } from 'node:path';
const raw=readFileSync(join(SITE,'axioms.txt'),'utf8'), report=new Map(raw.split('\n').filter(l=>l.trim()&&!l.startsWith('#')).map(l=>{const i=l.indexOf(':');return [l.slice(0,i),l.slice(i+1).trim().split(/, */).filter(Boolean)]}));
const message=a=>a===undefined?'Axioms not audited for this piece':a.length?'Audited axioms: '+a.join(', '):'No axioms (audited)';
const pages=readdirSync(join(SITE,'p')).filter(s=>s.endsWith('-proof.html'));
const evidence=t=>t.js("[document.querySelector('#audit-subject').textContent,document.querySelector('#audit-set').textContent]");
const picked=new Set(), expectedNames=new Set();
let states=0,pieces=0;
async function go(t,page){await t.go('p/'+page,0);for(let i=0;i<200;i++){if(await t.js('!!window.climb'))return;await sleep(25)}assert.fail('Viewer did not open: '+page)}
async function sweep(t,w,h,all){
 for(const page of pages){
  await go(t,page);
  const D=JSON.parse(readFileSync(join(SITE,'assets/t',page.slice(0,-11)+'.json'),'utf8')), heads=D.heads.map(i=>D.all[i].n), known=heads.every(n=>report.has(n));
  const root=heads.length===1?[heads[0],message(report.get(heads[0]))]:known?['Union of audited headlines',message([...new Set(heads.flatMap(n=>report.get(n)))].sort())]:['Headline audit incomplete','Some headlines have no report; the union is unknown.'];
  assert.deepEqual(await evidence(t),root,page+' root evidence');
  for(let k=0;k<2;k++){
   if(k)await t.js("document.querySelector('#next').click()");
   assert.deepEqual(await t.js(`(()=>{const q=s=>document.querySelector(s),g=q('.reader-guide'),b=q('.guide-body'),a=q('#axiom-evidence'),hit=e=>{const r=e.getBoundingClientRect();return !!r.width&&!!r.height&&e.contains(document.elementFromPoint(r.x+r.width/2,r.y+r.height/2))},L=[];
   if(!hit(g.querySelector('summary')))L.push('summary obscured');
   if(!q('.of h1 a').checkVisibility()||!q('.of .tag').checkVisibility())L.push('missing identification');
   if(q('.pane').clientHeight<80)L.push('code panel too small');
   if(q('.cl')&&getComputedStyle(q('.cl'),'::before').display==='none')L.push('missing line numbers');
   if(document.documentElement.scrollWidth>innerWidth||document.documentElement.scrollHeight>innerHeight)L.push('document overflows');
   if(a.href!==new URL('../axioms.txt',location.href).href)L.push('wrong evidence URL');
   g.open=true;const r=b.getBoundingClientRect();
   if(r.left< -1||r.top< -1||r.right>innerWidth+1||r.bottom>innerHeight+1||b.scrollWidth>b.clientWidth+1)L.push('guide overflows');
   a.scrollIntoView({block:'nearest',behavior:'instant'});if(!hit(a))L.push('audit link obscured');
   const last=b.querySelector('dl>div:last-child dd');last.scrollIntoView({block:'nearest',behavior:'instant'});if(!hit(last))L.push('end unreachable');
   g.open=false;b.scrollTop=0;return L})()`),[],page+' '+w+'×'+h+' state '+k);states++;
  }
  if(all){
   D.all.forEach(p=>{if(report.has(p.n))expectedNames.add(p.n)});
   const eligible=await t.js('Array.from(climb.ways.keys()).filter(i=>climb.A[i].c)'), tested=eligible.filter(i=>report.has(D.all[i].n)), unknown=eligible.find(i=>!report.has(D.all[i].n));
   if(unknown!==undefined)tested.push(unknown);
   assert.deepEqual(await t.js(`(()=>{const s=document.querySelector('#audit-subject'),a=document.querySelector('#audit-set');return ${JSON.stringify(tested)}.map(i=>{climb.pick(climb.ways.get(i),false);return [s.textContent,a.textContent]})})()`),tested.map(i=>[D.all[i].n,message(report.get(D.all[i].n))]),page+' selected evidence');
   tested.forEach(i=>{if(report.has(D.all[i].n))picked.add(D.all[i].n)});pieces+=tested.length;
   for(const [i,p] of D.all.entries())if(p.c&&p.k!=='theorem'&&report.has(p.n)&&!eligible.includes(i)){
    await t.js("document.querySelector('.of h1 a').focus()");await key(t,'/');await t.js("document.querySelector('.seek input').select()");
    await t.S('Input.insertText',{text:p.n});await key(t,'Enter');
    assert.deepEqual(await evidence(t),[p.n,message(report.get(p.n))],page+' searchable definition');
    picked.add(p.n);pieces++;
   }
  }
  assert.deepEqual(t.errors.splice(0),[],page);
 }
}
async function keys(t){
 await go(t,'erdos_0835-proof.html');
 assert.equal(await t.js("fetch(document.querySelector('#axiom-evidence').href).then(r=>r.ok?r.text():null)"),raw);
 const focus=s=>t.js(`document.querySelector(${JSON.stringify(s)}).focus()`),way=()=>t.js('climb.way');
 await focus('.reader-guide summary');await key(t,'Enter');await key(t,'Tab');
 assert.equal(await t.js("document.activeElement.matches('.guide-body')"),true);
 await key(t,'Tab');assert.equal(await t.js('document.activeElement.id'),'axiom-evidence');
 await key(t,'ArrowRight');assert.deepEqual(await way(),[]);
 for(const type of ['keyDown','keyUp'])await t.S('Input.dispatchKeyEvent',{type,key:'/',code:'Slash',modifiers:2,windowsVirtualKeyCode:191});
 assert.equal(await t.js('document.activeElement.id'),'axiom-evidence');
 await key(t,'Escape');assert.equal(await t.js("!document.querySelector('.reader-guide').open&&document.activeElement.matches('.reader-guide summary')"),true);
 await focus('.of h1 a');await key(t,'ArrowRight');assert.notDeepEqual(await way(),[]);await key(t,'ArrowLeft');assert.deepEqual(await way(),[]);
 for(const [j,canvas] of ['#mobile','#whole'].entries()){
  await t.js(`document.querySelectorAll('.hold .tray button')[${j}].click()`);await focus(canvas);
  for(const [k,path] of [['ArrowLeft',[]],['ArrowUp',[0]],['ArrowRight',[1]],['ArrowLeft',[0]],['ArrowDown',[]],['ArrowUp',[0]],['Home',[]]]){await key(t,k);assert.deepEqual(await way(),path,canvas+' '+k)}
 }
 await key(t,'/');assert.equal(await t.js("document.activeElement.matches('.seek input')"),true);
 await key(t,'/');assert.equal(await t.js('document.activeElement.value'),'/');await key(t,'Escape');assert.equal(await t.js('document.activeElement.value'),'');
 await key(t,'ArrowDown');assert.equal(await t.js("document.activeElement.matches('.seek .go')"),true);await key(t,'ArrowUp');assert.equal(await t.js("document.activeElement.matches('.seek input')"),true);
 await t.S('Input.insertText',{text:'isStarter_missedPairs'});await key(t,'ArrowLeft');assert.deepEqual(await way(),[]);
 await key(t,'Enter');assert.equal(await t.js("document.querySelector('.about h2').textContent"),'isStarter_missedPairs');
 await key(t,'/');await key(t,'Escape');await key(t,'Escape');
 assert.equal(await t.js("document.querySelector('#piece .tray [aria-pressed=true]').textContent"),'Its file');
}
try{
 for(const [w,h] of [[320,568],[812,375],[1024,700],[1440,900]]){
  const t=await tab({w,h,calm:true,scale:1});if(w===320)await keys(t);await sweep(t,w,h,w===320);await t.close();
 }
 assert.deepEqual(picked,expectedNames);
 console.log(`${states} reader states across ${pages.length} viewers; ${pieces} declaration evidence checks (${picked.size} distinct audited names); keyboard passed`);done(0);
}catch(e){console.error(e);done(1)}
