/* Confirm the readable CSS and the delivered CSS have the same browser rules. */
import { tab, done } from './chrome.mjs';
const t = await tab();
await t.go('index.html', 100);
const result = await t.js(`(async () => {
  const sources = await Promise.all(['src/site.css', 'assets/site.css'].map(
    async path => {
      const response = await fetch(path);
      if (!response.ok) throw Error(path + ': ' + response.status);
      return response.text();
    }
  ));
  const rules = sources.map(source => {
    const sheet = new CSSStyleSheet();
    sheet.replaceSync(source);
    return Array.from(sheet.cssRules, r => r.cssText);
  });
  return { count: rules[0].length, difference: rules[0].length !== rules[1].length
    ? 'different rule count'
    : rules[0].findIndex((r, i) => r !== rules[1][i]) };
})()`);
const ok = result.count > 50 && result.difference === -1;
console.log(ok ? result.count + ' top-level CSS rules unchanged by minification'
  : 'PROBLEM: CSS differs: ' + JSON.stringify(result));
await t.close();
done(ok ? 0 : 1);
