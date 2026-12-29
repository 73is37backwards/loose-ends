/* Each lazily delivered model must produce precisely the same scene as the
   catalogue source. This checks every model, including the static fallback. */
'use strict';
const fs = require('fs'), vm = require('vm'), assert = require('assert');
const path = require('path'), assets = path.join(__dirname, '../assets');
const source = name => fs.readFileSync(path.join(assets, name), 'utf8');
function context(model) {
  const ctx = {
    console, matchMedia: () => ({ matches: false }),
    document: { documentElement: { dataset: {} } },
    addEventListener() {}
  };
  ctx.window = ctx;
  vm.createContext(ctx);
  vm.runInContext(source('solid.js'), ctx);
  if (model.startsWith('models/')) vm.runInContext(source('models/core.js'), ctx, { filename: 'models/core.js' });
  vm.runInContext(source(model), ctx, { filename: model });
  return ctx;
}
function scene(ctx, slug) {
  const { cap, make } = ctx.OBJ[slug];
  const s = make();
  return JSON.stringify({ cap, pieces: s.pieces, cam: s.cam, open: s.open });
}
const all = context('objects.js'), { gzipSync } = require('zlib');
const bytes = name => gzipSync(source(name)).length, models = Object.keys(all.OBJ);
const fixed = bytes('solid.js') + bytes('models/core.js');
let min = Infinity, max = 0;
for (const slug of Object.keys(all.OBJ)) {
  const size = bytes('models/' + slug + '.js');
  assert(size < 2048, slug + ' contains more than 2 KiB of compressed definition');
  min = Math.min(min, size); max = Math.max(max,size);
  const isolated = context('models/' + slug + '.js');
  assert.deepStrictEqual(Object.keys(isolated.OBJ), [slug], slug + ' contains other models');
  assert.strictEqual(scene(isolated, slug), scene(all, slug), slug + ' changed its scene');
}
console.log(models.length + ' models, all identical to the full source; ' + min + '–' + max +
  ' gzip bytes per definition, ' + fixed + ' shared bytes');
require('child_process').execFileSync(process.env.PYTHON || 'python3', [path.join(__dirname, 'model-growth.py')], {stdio:'inherit'});
