/* Real clipboard permissions, stable feedback, reachable native disclosures. */
import assert from 'node:assert/strict';
import { BASE, done, drag, key, send, sleep, tab } from './chrome.mjs';
const origin=new URL(BASE).origin,grant=()=>send('Browser.grantPermissions',{origin,permissions:['clipboardReadWrite','clipboardSanitizedWrite']});
async function wait(t,e){for(let i=0;i<80;i++){if(await t.js(e))return;await sleep(50)}assert.fail('Timeout: '+e)}
async function deny(t){
 for(const allowWithoutSanitization of [false,true])await send('Browser.setPermission',{permission:{name:'clipboard-write',allowWithoutSanitization},setting:'denied',origin});
 assert.equal(await t.js("navigator.permissions.query({name:'clipboard-write'}).then(p=>p.state)"),'denied');
}
async function title(t){
 await t.go('p/haar_induced_cycles.html',80);await t.js('document.fonts.ready.then(()=>true)');
 await drag(t,await t.js(`(()=>{const n=document.querySelector('.top h1').firstChild;return [0,1,2,3].map(i=>{const r=document.createRange();r.setStart(n,i);r.collapse(true);const b=r.getBoundingClientRect();return [b.x,b.y+b.height/2]})})()`));
 assert.equal(await t.js('getSelection().toString()'),await t.js("document.querySelector('.top h1').textContent.slice(0,3)"),'headline is not selectable');
 assert.equal(await t.js("!Array.from(document.scripts).some(s=>s.src.includes('/solid.js'))"),true);
}
async function rail(t,w,h){
 await t.go('p/erdos_0835.html',80);
 await t.js("window.rail=document.querySelector('.details-rail');window.d=rail.querySelector('details');window.last=Array.from(rail.querySelectorAll('dd a')).at(-1)");
 assert.equal(await t.js('d.open'),w>1000);
 if(w<=1000){
  assert.equal(await t.js("rail.getBoundingClientRect().bottom<=document.querySelector('.body>.text').getBoundingClientRect().top+1"),true);
  await t.js("d.querySelector('summary').focus()");await key(t,'Enter');
 }
 assert.equal(await t.js('d.open'),true);
 const pos=w>1000&&h>=1000?'sticky':'static';await wait(t,`getComputedStyle(rail).position===${JSON.stringify(pos)}`);
 if(pos==='sticky'){
  await t.js("rail.scrollIntoView({block:'start',behavior:'instant'});scrollBy({top:100,behavior:'instant'})");
  const y=await t.js('rail.getBoundingClientRect().top');await t.js("scrollBy({top:64,behavior:'instant'})");assert.ok(Math.abs((await t.js('rail.getBoundingClientRect().top'))-y)<1);
 }
 await t.js("last.scrollIntoView({block:'center',behavior:'instant'});last.focus({preventScroll:true})");
 assert.equal(await t.js("(()=>{const r=last.getClientRects()[0];return !!r&&last.contains(document.elementFromPoint(r.left+r.width/2,r.top+r.height/2))})()"),true,'last detail link obscured');
}
async function citations(t){
 await t.go('p/erdos_0835.html',80);await t.js('document.fonts.ready.then(()=>true)');
 assert.equal(await t.js("document.querySelectorAll('.citation-entry details').length"),2);
 const sample="([b,d,code.parentElement].map(x=>{const r=x.getBoundingClientRect();return [r.x,r.y,r.width,r.height]}))";
 for(let i=0;i<2;i++){
  await t.js(`window.d=document.querySelectorAll('.citation-entry details')[${i}];window.b=d.querySelector('.copy-code');window.statusNode=d.querySelector('[role=status]');window.code=d.querySelector('pre code');d.querySelector('summary').focus()`);
  assert.equal(await t.js('d.open'),false);await key(t,'Enter');
  assert.equal(await t.js('d.open&&b.offsetWidth>=40&&b.offsetHeight>=40'),true);
  assert.equal(await t.js('code.parentElement.scrollWidth<=code.parentElement.clientWidth+1'),true);
  await t.js("b.scrollIntoView({block:'center',behavior:'instant'});b.focus()");
  const before=await t.js(sample),expected=await t.js('code.textContent');
  await key(t,'Enter');await wait(t,"statusNode.textContent==='Copied'");
  assert.equal(await t.js('navigator.clipboard.readText()'),expected);
  assert.equal(await t.js('document.activeElement===b'),true);assert.deepEqual(await t.js(sample),before);
  await wait(t,'statusNode.textContent===""');assert.deepEqual(await t.js(sample),before);
  await t.js("d.querySelector('summary').focus()");await key(t,'Enter');
 }
 await t.js("d.querySelector('summary').focus()");await key(t,'Enter');await deny(t);
 await t.js("document.execCommand=()=>false;b.scrollIntoView({block:'center',behavior:'instant'});b.focus()");
 const dims="([b,d,code.parentElement].map(x=>[x.offsetWidth,x.offsetHeight]))",before=await t.js(dims);
 await key(t,'Enter');await wait(t,"statusNode.textContent==='Code selected. Use your copy command.'");
 assert.equal(await t.js('getSelection().toString()'),await t.js('code.textContent'));
 assert.equal(await t.js('document.activeElement===b'),true);assert.deepEqual(await t.js(dims),before);await grant();
}
async function command(t){
 await t.go('p/kimberling_moses_complementary.html',80);
 const expected=await t.js("window.b=document.querySelector('[aria-label=\"Copy code\"]');b.focus();b.closest('.code-block').querySelector('pre code').textContent");
 await deny(t);await key(t,'Enter');await wait(t,"b.closest('.code-block').querySelector('[role=status]').textContent==='Copied'");
 assert.equal(await t.js('document.activeElement===b'),true);await grant();assert.equal(await t.js('navigator.clipboard.readText()'),expected);
}
async function noScripts(t){
 assert.deepEqual(t.errors.splice(0),[]);const disabled=new Set();
 const remember=async()=>{for(const url of await t.js('Array.from(document.scripts,s=>s.src).filter(Boolean)'))disabled.add(' '+url)};
 await t.S('Emulation.setScriptExecutionDisabled',{value:true});
 await t.go('p/erdos_0835.html',80);await remember();
 for(const s of ['.details-rail details','.citation-entry details']){
  await t.js(`window.d=document.querySelector(${JSON.stringify(s)});d.querySelector('summary').focus()`);assert.equal(await t.js('d.open'),false);await key(t,'Enter');assert.equal(await t.js('d.open'),true);
 }
 assert.equal(await t.js("document.querySelector('.citation-entry pre code').checkVisibility()"),true);
 await t.go('p/erdos_0835-proof.html',80);await remember();await t.js("document.querySelector('.reader-guide summary').focus()");await key(t,'Enter');
 assert.equal(await t.js("document.querySelector('.reader-guide').open&&document.querySelector('#axiom-evidence').checkVisibility()"),true);
 await t.S('Emulation.setScriptExecutionDisabled',{value:false});
 // Disabled JavaScript may report a loadingFailed event with empty errorText.
 assert.deepEqual(t.errors.splice(0).filter(error=>!disabled.has(error)),[]);
}
try{
 await grant();
 for(const w of [320,1280]){
  const t=await tab({w,h:w===320?568:800,touch:w===320,calm:true,scale:1});
  await title(t);await citations(t);await command(t);if(w===320){await rail(t,320,568);await noScripts(t)}
  assert.deepEqual(t.errors,[]);await t.close();
 }
 for(const h of [400,1300]){const t=await tab({w:1440,h,scale:1,calm:true});await rail(t,1440,h);assert.deepEqual(t.errors,[]);await t.close()}
 console.log('Both citations and verification command: native and legacy clipboard, denied selection, stable geometry and focus; selectable title, reachable source rails and no-JS disclosures');done(0)
}catch(e){console.error(e);done(1)}
