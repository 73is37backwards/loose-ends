/* Each page gets one compact stylesheet, identical to the readable rules
   for that page after omitting the intentionally page-specific rules. */
import { tab, done } from './chrome.mjs';
const t = await tab();
const results = [];
for (const [page, sheet] of [['index.html', 'site'], ['experiences.html', 'experiences']]) {
  await t.go(page, 100);
  results.push(await t.js(`(async () => {
    const read = async url => {
      const r = await fetch(url);
      if (!r.ok) throw Error(url + ': ' + r.status);
      return r.text();
    };
    const installed = [...document.querySelectorAll('link[rel="stylesheet"]')];
    if (installed.length !== 1 || !new URL(installed[0].href).pathname.endsWith('/${sheet}.css')) {
      throw Error('wrong stylesheet on ${page}');
    }
    const source = await read('src/site.css');
    const reference = source.replace(
      /\\/\\* @bundle (\\w+) \\*\\/([\\s\\S]*?)\\/\\* @endbundle \\*\\//g,
      (_, name, block) => name === '${sheet}' ? block : ''
    );
    const cssom = css => {
      const obj = new CSSStyleSheet();
      obj.replaceSync(css);
      return [...obj.cssRules].map(rule => rule.cssText);
    };
    const expected = cssom(reference);
    const actual = cssom(await read(installed[0].href));
    const ok = expected.length > 50 && expected.length === actual.length
      && expected.every((rule, index) => rule === actual[index]);
    return {sheet: '${sheet}', count: actual.length, ok};
  })()`));
}
await t.close();
console.log(results);
done(results.every(r => r.ok) ? 0 : 1);
