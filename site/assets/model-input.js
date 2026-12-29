/* Problem figures open as pictures. Only a pointer or an arrow key on the
   drawing loads the renderer and this problem's geometry. */
(function () {
  'use strict';
  const box = document.querySelector('.obj[data-code]');
  if (!box) return;
  const code = box.dataset.code.split(' ').map(x => new URL(x, location.href).href);
  const { calm } = Shell;
  let v = null, state = 0, keyYaw = 0, keyPitch = 0;
  Shell.onTheme(() => { if (v) { v.still(true); fitAfterTurn(); } });
  const control = box.querySelector('.model-control');
  control.tabIndex = 0;
  control.setAttribute('role', 'application');
  control.setAttribute('aria-describedby', 'object-help');
  control.setAttribute('aria-keyshortcuts', 'ArrowLeft ArrowRight ArrowUp ArrowDown');
  const load = src => new Promise((ok, no) => { const s = document.createElement('script'); s.src = src; s.onload = ok; s.onerror = no; document.head.append(s); }), frame = () => new Promise(r => requestAnimationFrame(r));
  const bring = async () => {
    if (state) return; state = 1;
    try {
      /* Avoid downloading any drawing code on a device with no suitable WebGL.
         The renderer still makes its own admission decision. Release this probe
         immediately, rather than keep a second rendering context active. */
      const probe = document.createElement('canvas').getContext('webgl2', {failIfMajorPerformanceCaveat:true, powerPreference:'high-performance'});
      if (!probe) throw 0;
      probe.getExtension('WEBGL_lose_context')?.loseContext();
      await load(code[0]);
      if (!Solid.ok) throw 0;
      await load(code[1]); await load(code[2]);
      const c = document.createElement('canvas'); c.setAttribute('aria-hidden', 'true'); box.append(c);
      const w = new Solid.View(c, OBJ[box.dataset.o].make, { dpr: 1.6, map: 1024, wide: true, sway: .35, lift: .14, zoom: .86, pan: () => 0 }); for (let i = 0; i < Solid.SETS; i++) { w.still(false, true); await frame(); }
      const cost = () => { w.still(false, true); Solid.sync(); const t = performance.now(); w.still(false, true); Solid.sync(); return performance.now() - t; }; if (cost() > 14) { w.taps = 1; w.o.dpr = 1.25; if (cost() > 24) throw 0; }
      v = w; state = 2; box.classList.add('live');
      if (at) look();
      if (keyYaw || keyPitch || dragYaw || dragPitch) {
        turn(keyYaw + dragYaw, keyPitch + dragPitch);
        keyYaw = keyPitch = dragYaw = dragPitch = 0;
      }
      let was = 0;
      new ResizeObserver(() => { if (was) { v.still(false); fitAfterTurn(); } was = 1; }).observe(c);
    } catch {
      state = -1; box.classList.add('fixed');
      control.removeAttribute('tabindex'); control.removeAttribute('aria-keyshortcuts');
      control.setAttribute('role', 'img');
      document.getElementById('object-help').textContent = 'Still picture on this device.';
      box.querySelector('canvas')?.remove();
    }
  };
  let p = null, at = null, seen = null, dragYaw = 0, dragPitch = 0;
  const lim = x => Math.max(.04 - v.scene.cam.pitch, Math.min(1.5 - v.scene.cam.pitch, x));
  function redraw() {
    if (!calm.matches) return v.wake();
    cancelAnimationFrame(v.raf); v.raf = v.vy = v.vp = 0;
    v.y = v.ty; v.p = v.tp; v.still(false);
  }
  /* Refit the input bounds after the silhouette has settled. Never sample
     pixels in the renderer's animation loop or during a drag. */
  let pendingFit = 0, sample;
  function fitAfterTurn() {
    if (!v?.held || p || pendingFit) return;
    pendingFit = requestAnimationFrame(function fit() {
      pendingFit = 0;
      if (p) return;
      if (v.raf) { pendingFit = requestAnimationFrame(fit); return; }
      if (!sample) {
        const c = document.createElement('canvas'); c.width = c.height = 96;
        sample = c.getContext('2d', { willReadFrequently:true });
      }
      const n = sample.canvas.width;
      sample.clearRect(0, 0, n, n); sample.drawImage(v.el, 0, 0, n, n);
      const pixels = sample.getImageData(0, 0, n, n).data;
      let l = n, r = -1, t = n, b = -1;
      for (let y = 0, i = 3; y < n; y++) for (let x = 0; x < n; x++, i += 4) {
        if (pixels[i] <= 2) continue;
        l = Math.min(l, x); r = Math.max(r, x); t = Math.min(t, y); b = Math.max(b, y);
      }
      if (l > r) return;
      const pct = a => a * 100 / n + '%';
      Object.assign(control.style, { left:pct(l), top:pct(t), width:pct(r-l+1), height:pct(b-t+1) });
    });
  }
  function turn(yaw, pitch) {
    v.grasp(); v.ty += yaw; v.tp = lim(v.tp + pitch);
    redraw(); fitAfterTurn();
  }
  control.addEventListener('keydown', e => {
    if (!['ArrowLeft', 'ArrowRight', 'ArrowUp', 'ArrowDown'].includes(e.key) || state < 0) return;
    e.preventDefault();
    const yaw = e.key === 'ArrowLeft' ? -.24 : e.key === 'ArrowRight' ? .24 : 0;
    const pitch = e.key === 'ArrowUp' ? -.16 : e.key === 'ArrowDown' ? .16 : 0;
    if (v) turn(yaw, pitch);
    else { keyYaw += yaw; keyPitch += pitch; bring(); }
  });
  const look = () => {
    if (calm.matches) return;
    const r = control.getBoundingClientRect();
    v.aim(1 - 2 * (at[0] - r.left) / r.width, 2 * (at[1] - r.top) / r.height - 1);
  };
  control.addEventListener('pointerdown', e => {
    if (state < 0 || p || !e.isPrimary || e.button !== 0) return;
    p = {id:e.pointerId, x:e.clientX, y:e.clientY, dx:0};
    control.setPointerCapture(e.pointerId);
    bring();
  });
  control.addEventListener('pointermove', e => {
    if (!e.isPrimary) return;
    if (p) {
      if (e.pointerId !== p.id) return;
      p.dx = e.clientX - p.x;
      const yaw = -p.dx * .009, pitch = e.pointerType === 'touch' ? 0 : (e.clientY - p.y) * .006;
      p.x = e.clientX; p.y = e.clientY;
      if (yaw || pitch) {
        if (v) turn(yaw, pitch);
        else { dragYaw += yaw; dragPitch += pitch; }
      }
      return;
    }
    if (e.pointerType !== 'mouse') return;
    at = [e.clientX, e.clientY];
    /* A page that scrolls under a still pointer does not count. */
    if (!state) {
      if (!seen) seen = at;
      else if (Math.hypot(at[0] - seen[0], at[1] - seen[1]) > 12) bring();
    } else if (v && !v.held) look();
  });
  function release(e) {
    if (!p || e.pointerId !== p.id) return;
    if (e.type !== 'pointerup') { dragYaw = dragPitch = 0; }
    else if (v) {
      if (e.pointerType === 'touch' && !v.held) { v.grasp(); redraw(); }
      else if (!calm.matches && p.dx) { v.ty -= p.dx * .03; v.wake(); }
    }
    p = null; fitAfterTurn();
  }
  for (const event of ['pointerup', 'pointercancel', 'lostpointercapture']) control.addEventListener(event, release);
  control.addEventListener('pointerleave', () => {
    seen = at = null;
    if (v && !v.held && !calm.matches) v.rest();
  });
})();
