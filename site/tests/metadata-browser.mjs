/* Native keyboard copy and the denial fallback on a signed paper. */
import assert from 'node:assert/strict';
import { tab, key, sleep, done } from './chrome.mjs';
const t = await tab({ w: 320, h: 568, touch: true });
try {
  await t.go('p/erdos_0835.html');
  assert.equal(await t.js(`[...document.querySelectorAll('.copy-code')].every(b=>b.offsetWidth>=40&&b.offsetHeight>=40)`), true, 'copy controls must have a 40px touch target');
  const expected = await t.js("document.querySelector('.code-block:has([aria-label=\"Copy citation\"]) pre code').textContent");
  await t.js(`Object.defineProperty(navigator,'clipboard',{configurable:true,value:{writeText:async text=>{window.copiedText=text}}});document.querySelector('[aria-label="Copy citation"]').focus()`);
  await key(t, 'Enter'); await sleep(120);
  assert.equal(await t.js('window.copiedText'), expected);
  assert.equal(await t.js("document.querySelector('.code-block:has([aria-label=\"Copy citation\"]) [role=status]').textContent"), 'Copied');
  await t.js(`Object.defineProperty(navigator,'clipboard',{configurable:true,value:{writeText:async()=>{throw Error('denied')}}});document.execCommand=()=>false;document.querySelector('[aria-label="Copy citation"]').focus()`);
  await key(t, 'Enter'); await sleep(120);
  assert.equal(await t.js('getSelection().toString()'), expected);
  assert.equal(await t.js("document.querySelector('.code-block:has([aria-label=\"Copy citation\"]) [role=status]').textContent"), 'Code selected. Use your copy command.');
  assert.equal(t.errors.length, 0, t.errors.join('\n'));
  console.log('Keyboard citation copy and denial fallback passed');
  await t.close(); done(0);
} catch (error) { console.error(error); await t.close(); done(1); }
