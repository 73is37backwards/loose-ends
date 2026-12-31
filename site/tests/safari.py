"""python3 site/tests/safari.py [light|dark|phone|narrow|back|smooth] : what a visitor with Safari sees and does, in the engine of Safari. macOS only, with the command line tools of Xcode.
light, dark, phone, narrow: errors, colours and empty drawings in every kind of page. back: going away and coming back, and typing fast. smooth: the frames that come late, to be run with nothing else running. Without arguments: all but smooth. Needs a server; test.py starts one.
rule: fields, theme-colours"""
import hashlib, json, os, re, select, subprocess, sys, tempfile, time
from pathlib import Path
SITE = Path(__file__).resolve().parent.parent; URL = os.environ.get("SITE_URL", "http://localhost:8765/site/")
WIDE = re.search(r"export const WIDE = `(.*?)`;", (SITE / "tests/chrome.mjs").read_text(), re.S)[1].strip().rstrip(";")      # the same look as in Chrome
src = SITE / "tests/safari.swift"; tool = Path(tempfile.gettempdir()) / f"loose-ends-safari-{hashlib.sha1(src.read_bytes()).hexdigest()[:10]}"
if not tool.exists(): part = tool.with_suffix(f".{os.getpid()}"); subprocess.run(["swiftc", "-O", "-suppress-warnings", str(src), "-o", str(part)], check=True); part.replace(tool)
P = subprocess.Popen([str(tool)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True); bad = []; T0 = time.time()
def tell(**m):
    P.stdin.write(json.dumps(m) + "\n"); P.stdin.flush()
    if not select.select([P.stdout], [], [], 40)[0]: P.kill(); sys.exit(f"  PROBLEM the engine of Safari does not answer to {str(m)[:200]}")
    l = P.stdout.readline(); return json.loads(l)["v"] if l else sys.exit("  PROBLEM the engine of Safari stopped")
def say(*x): x in bad or print("  PROBLEM", *x); bad.append(x)
def js(code):
    r = tell(do="js", code=code)
    if isinstance(r, dict) and "error" in r: say("script:", r["error"], "in", code[:80]); return None
    return r
def go(p, wait=1.0):
    r = tell(do="go", url=URL + p, wait=wait)
    if r != "ok": say(p, r)
def sound(at):
    """no errors, nothing wider than the window, the colours of the style sheet in the drawings, and no drawing that is empty"""
    r = js("const L=[...__bad,..." + WIDE + "];" + """
if(window.Flat){const i=document.createElement('i');document.body.append(i);for(const k in Flat.P){i.style.color='var(--'+k+')';if(getComputedStyle(i).color!==Flat.P[k])L.push('the colour '+k+' is '+Flat.P[k])}i.remove()}
for(const c of document.querySelectorAll('canvas:not(.glass)')){const r=c.getBoundingClientRect();if(!r.width||r.bottom<60||r.top>innerHeight-60||getComputedStyle(c).visibility==='hidden')continue;const g=c.getContext('2d');if(!g)continue;const d=g.getImageData(0,0,c.width,c.height).data;let on=0,black=0;for(let i=3;i<d.length;i+=164)if(d[i]>40){on++;if(d[i]>250&&d[i-1]+d[i-2]+d[i-3]===0)black++}if(!on)L.push('an empty drawing: '+(c.id||c.dataset.room));if(black>on*.2)L.push('a black drawing: '+(c.id||c.dataset.room))}
for(const m of document.images){const r=m.getBoundingClientRect();if(r.width&&r.bottom>0&&r.top<innerHeight&&m.complete&&!m.naturalWidth)L.push('a picture that does not open: '+m.src)}return L""")
    for x in r or []: say(at, x)
SET = "const e=document.querySelector('%s');e.value='%s';e.dispatchEvent(new Event('input',{bubbles:true}));await new Promise(r=>setTimeout(r,900));"
# narrow is 320 and the scroll bar of a computer
VIEWS = {"light": (1440, 850, False), "dark": (1440, 850, True), "phone": (390, 800, True), "narrow": (337, 640, False)}; PARTS = sys.argv[1:] or [*VIEWS, "back"]
if set(PARTS) - {*VIEWS, "back", "smooth"}: P.kill(); sys.exit(__doc__)
for w, h, dark in (VIEWS[p] for p in PARTS if p in VIEWS):
    tell(do="size", w=w, h=h, dark=dark)
    for p in ("experiences.html", "problems.html", "p/oneill_spiro_s3.html", "p/erdos_0727.html", "p/zelinsky_anti_tau-proof.html", "p/erdos_0835-proof.html", "404.html"):
        os.environ.get("TALK") and print(f"{time.time() - T0:.1f}", w, dark, p, flush=True); go(p); n = 0
        while n < 24 and not js(f"scrollTo({{top:{n}*innerHeight*.9,behavior:'instant'}});await new Promise(r=>setTimeout(r,350));return scrollY+innerHeight>=document.documentElement.scrollHeight-2"): sound(f"{p} at {w}{' dark' if dark else ''}:"); n += 1
        sound(f"{p} at {w}{' dark' if dark else ''}:")
if "light" in PARTS:      # the experience has a stage of its own: every scene comes, and the graphics card has no complaint
    tell(do="size", w=1440, h=850); go("circle.html", 4)
    r = js("""const P=window.__thread;if(!P)return ['no stage'];if(document.querySelector('#stage[data-bare]'))return ['not drawn'];const L=[];for(const s of P.SCENES){P.go(s.id);P.still(2);await new Promise(r=>setTimeout(r,120));if(P.state.id!==s.id)L.push(s.id+' does not come');}const e=P.E.gl?P.E.gl.getError():P.E.G.faults[0];if(e)L.push('error '+e);return L""")
    if r: say("circle.html:", r)
    sound("circle.html:")
if "back" in PARTS:
    tell(do="size", w=1440, h=850)
    # away and back: the page comes back from memory, and what its fields say must be what it shows
    go("problems.html"); js(SET % ("#q", "hardy")); a = js("window.__same=1;return [document.querySelector('#q').value,document.querySelector('#count').innerText,location.search]"); js("document.querySelector('.card:not([hidden])').click()"); tell(do="wait", wait=1.5)
    if "/p/" not in js("return location.pathname"): say("a card does not open its problem")
    tell(do="back", wait=1.5)
    b = js("return [document.querySelector('#q').value,document.querySelector('#count').innerText,location.search]")
    if a != b or a[0] != "hardy" or a[2] != "?q=hardy": say("the search does not survive going back:", a, b)
    js("document.querySelector('#wipe').click();await new Promise(r=>setTimeout(r,600))"); c = js("return [document.querySelector('#q').value,document.querySelector('#count').innerText,location.search]")
    if c[0] or c[2] or c[1] != js("return document.querySelectorAll('.card').length+' problems'"): say("the cross does not clear the search after going back:", c)
    # Safari refuses too many changes of the address in a short time: typing fast must neither fail nor leave an old one.
    # Messages and not timers: with the screen locked macOS lets a chain of timers run once or twice in a second
    go("problems.html"); js("const q=document.querySelector('#q'),c=new MessageChannel();for(let i=0;i<160;i++){q.value='graph'.slice(0,1+i%5);q.dispatchEvent(new Event('input',{bubbles:true}));for(const e=performance.now()+8;performance.now()<e;)await new Promise(r=>{c.port1.onmessage=r;c.port2.postMessage(0)})}q.value='golden';q.dispatchEvent(new Event('input',{bubbles:true}));await new Promise(r=>setTimeout(r,2600))")
    if js("return location.search") != "?q=golden": say("after typing fast the address is", js("return location.search"))
    sound("after typing fast:")
if "smooth" in PARTS:
    tell(do="size", w=1440, h=850)
    ROLL = """const D=[],H=document.documentElement.scrollHeight-innerHeight;let p=performance.now(),t0=p;await new Promise(r=>{(function f(){const n=performance.now();D.push(n-p);p=n;const s=(n-t0)/1000,u=s%2;scrollTo({top:H*(u<1?u:2-u),behavior:'instant'});s<4?requestAnimationFrame(f):r()})()});D.splice(0,2);return [D.reduce((a,b)=>a+b)/D.length,Math.max(...D),D.filter(x=>x>25).length,D.length]"""
    for p in ("experiences.html", "problems.html", "p/hardy_finite_interval.html", "p/zelinsky_anti_tau-proof.html", "p/balanced_beta_designs-proof.html"):
        best = None      # the machine itself stops now and then; a page that is slow is slow every time
        for _ in range(3):
            go(p, 1.5); m = js(ROLL); best = min(best or m, m, key=lambda x: (x[0] > 18, x[2]))
            if best[2] <= 3 and best[0] <= 18: break      # one long stop is one late frame, and it still spoils the mean
        print(f"{p}: mean {best[0]:.1f} ms, worst {best[1]:.0f} ms, {best[2]} of {best[3]} frames late")
        if best[2] > 6 or best[0] > 18: say(p, "is not smooth in Safari")
P.stdin.write('{"do":"quit"}\n'); P.stdin.close(); print(f"{len(set(bad))} problems in Safari" if bad else "Safari: all is well"); sys.exit(bool(bad))
