/* node site/draw.mjs [slug ...] : draws the small and the large picture of each problem, light and dark, into assets/o/.
   Run it after changing assets/objects.js or assets/solid.js. Needs Chrome, the local server on port 8765, and Python with Pillow 11.3 or later. */
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'; import { tmpdir } from 'node:os'; import { join } from 'node:path'; import { spawnSync } from 'node:child_process'; import { createHash } from 'node:crypto'; import { SITE, done, tab } from './tests/chrome.mjs';
const dir = join(SITE, 'assets/o'), tmp = mkdtempSync(join(tmpdir(), 'draw-')), t = await tab(); process.on('exit', () => rmSync(tmp, { recursive: true, force: true })); mkdirSync(dir, { recursive: true }); await t.go('tests/objects.html', 300);
const slugs = process.argv.length > 2 ? process.argv.slice(2) : await t.js('Object.keys(OBJ)');
/* the small picture is drawn three times larger and reduced, which gives clean edges and small files. The object itself, without its shadow, always
   fills the same box in the middle: 440 x 412 of 560 x 526. That keeps every drawing away from the edges of its card. */
const png = `async c=>{const b=new Uint8Array(await(await new Promise(r=>c.toBlob(r,'image/png'))).arrayBuffer());let o='';for(let i=0;i<b.length;i+=32768)o+=String.fromCharCode(...b.subarray(i,i+32768));return btoa(o)}`;
/* the large picture at the top of a page: what the 3D code draws at rest in a canvas 1200 high, cut to its ink. Both themes share one box. */
const big = s => `(async()=>{const s=OBJ['${s}'].make(),F=s.frame(1.065),H=1200,W=2*Math.ceil(600*Math.max(1.8,F.X/F.Y*1.25)),K=2,mk=(w,h)=>{const c=document.createElement('canvas');c.width=w;c.height=h;return c},a=mk(W*K,H*K),out=[];let x0=1e4,x1=0,y0=1e4,y1=0;
for(const dark of [false,true]){Solid.paint(a.getContext('2d'),s,{w:W*K,h:H*K,map:1024,wide:true,zoom:.86,dark,fresh:true});const c=mk(W,H),g=c.getContext('2d',{willReadFrequently:true});g.imageSmoothingQuality='high';g.drawImage(a,0,0,W,H);out.push(c);const D=g.getImageData(0,0,W,H).data;for(let y=0,i=3;y<H;y++)for(let x=0;x<W;x++,i+=4)if(D[i]>2){if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y}}
const w=x1-x0+1,h=y1-y0+1,f=v=>+v.toFixed(4),L=[];s.free();for(const c of out){const d=mk(w,h);d.getContext('2d').drawImage(c,-x0,-y0);L.push(await(${png})(d))}
return [L,'--a:'+f(Math.max(1,F.X/F.Y))+';--x:'+f((x0-W/2)/H)+';--y:'+f((y0-H/2)/H)+';--w:'+f(w/H),'width="'+w+'" height="'+h+'"']})()`;
/* the stamp of the code behind each picture; objects() in data.py does the same sum */
const src = readFileSync(join(SITE, 'assets/objects.js'), 'utf8'), BLOCK = /^  def\('([a-z0-9_]+)', '((?:[^'\\]|\\.)*)'[^\n]*(?:\n(?!  \S)[^\n]*)*(?:\n  \}[^\n]*)?/gm, rest = readFileSync(join(SITE, 'assets/solid.js'), 'utf8') + src.replace(BLOCK, '').replace(/\n+/g, '\n'), stamp = Object.fromEntries([...src.matchAll(BLOCK)].map(m => [m[1], createHash('sha1').update(rest + m[0]).digest('hex').slice(0, 10)]));
const file = join(SITE, 'heroes.txt'), old = existsSync(file) ? readFileSync(file, 'utf8').split('\n').filter(l => l && l[0] !== '#').map(l => l.split(' | ')) : [], places = new Map(old.map(([s, ...r]) => [s, r])), all = await t.js('Object.keys(OBJ)');
const small = (s, dark) => `(async()=>{const mk=(w,h)=>{const c=document.createElement('canvas');c.width=w;c.height=h;return c},a=mk(1680,1578),c=mk(560,526),s=OBJ['${s}'].make();Solid.paint(a.getContext('2d'),s,{w:1680,h:1578,map:2048,dark:${dark},fresh:true});const D=a.getContext('2d').getImageData(0,0,1680,1578).data;let x0=1e4,x1=0,y0=1e4,y1=0;for(let y=0,i=3;y<1578;y++)for(let x=0;x<1680;x++,i+=4)if(D[i]>225){if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y}const k=Math.min(440/(x1-x0),412/(y1-y0),.36),X=(x0+x1)/2,Y=(y0+y1)/2,g=c.getContext('2d');/* once more, now that its card is known: the shadow ends inside it */Solid.paint(a.getContext('2d'),s,{w:1680,h:1578,map:2048,dark:${dark},edge:[X,1578-Y,278/k,261/k]});s.free();g.imageSmoothingQuality='high';g.drawImage(a,280-X*k,263-Y*k,1680*k,1578*k);return (${png})(c)})()`;
const save = (name, b) => writeFileSync(join(tmp, name + '.png'), Buffer.from(b, 'base64')), left = [...slugs];
const work = async t => { while (left.length) { const s = left.shift(), [L, ...place] = await t.js(big(s)); places.set(s, [...place, stamp[s]]); for (const [i, k] of ['light', 'dark'].entries()) { save(`${s}-${k}-big`, L[i]); save(`${s}-${k}`, await t.js(small(s, !!i))); } } };
const second = await tab(); await second.go('tests/objects.html', 300); await Promise.all([work(t), work(second)]);
writeFileSync(file, '# slug | place of the large picture, in heights of the canvas | its size | stamp of the code that drew it. Written by draw.mjs\n' + all.filter(s => places.has(s)).map(s => [s, ...places.get(s)].join(' | ')).join('\n') + '\n');
const py = `import sys, glob, os
from concurrent.futures import ThreadPoolExecutor as T
from PIL import Image
a, b = sys.argv[1:]; F = glob.glob(a + '/*.png'); out = lambda f: os.path.join(b, os.path.basename(f)[:-3] + 'avif')
with T(4) as t: list(t.map(lambda f: Image.open(f).save(out(f), 'AVIF', quality=50 if '-big' in f else 58, speed=4, max_threads=1), F))
print(len(F), 'pictures,', sum(os.path.getsize(out(f)) for f in F) // 1024, 'KB')`;
const r = spawnSync('python3', ['-c', py, tmp, dir], { encoding: 'utf8' }); console.log(r.stdout + r.stderr); done(r.status);
