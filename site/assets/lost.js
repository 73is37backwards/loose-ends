/* 404 page: a fractured mathematical orrery and two live Verlet-physics snapped threads.
   Hovering gently attracts a loose tip (never pushes cables away or off-screen),
   dragging lets you pull the two ends together to reconnect them into a continuous strummable green cord,
   and pulling the restored cord sharply snaps it cleanly back into two loose ends. */
(function () {
  'use strict';
  const root = document.getElementById('lost'), canvas = document.getElementById('field');
  if (!root || !canvas || !window.Flat) return;

  const { calm, onTheme } = Shell, { clamp, TAU } = Flat;
  const lim = (x, lo, hi) => x < lo ? lo : x > hi ? hi : x;
  const core = root.querySelector('.opening-core');
  const knot = root.querySelector('.lost-knot');
  const codeEl = root.querySelector('.lost-code');
  const pathEl = document.getElementById('lost-path');

  if (pathEl && location.pathname && !/\/404(?:\.html)?$/.test(location.pathname)) {
    const cleanPath = decodeURIComponent(location.pathname).replace(/\s+/g, '');
    if (cleanPath) pathEl.textContent = 'No page at ' + cleanPath;
  }

  /* Simulation state */
  const dust = [], nodes = [], ripples = [], sparks = [], threads = [];
  let W = 0, H = 0, ready = false, elapsed = 0;
  let pointer = null, drag = null, hotThread = -1;
  let joined = null; /* When connected: { pts, seg, ax0, ay0, ax1, ay1, pulse, snapT } */
  let camX = 0, camY = 0, camVX = 0, camVY = 0;
  let zone = { cx: 0, cy: 0, rx: 240, ry: 170 };

  const setBadge = restored => {
    if (!codeEl) return;
    codeEl.innerHTML = restored
      ? '<span class="mark" aria-hidden="true"></span><span class="num">404</span> · Thread reconnected'
      : '<span class="mark refuted" aria-hidden="true"></span><span class="num">404</span> · Page not found';
  };

  const measureZone = () => {
    const rr = root.getBoundingClientRect(), cc = core.getBoundingClientRect();
    const mobile = W < 760;
    zone = {
      cx: cc.left - rr.left + cc.width / 2,
      cy: cc.top - rr.top + cc.height / 2,
      rx: mobile ? W : cc.width / 2 + 36,
      ry: cc.height / 2 + (mobile ? 32 : 26)
    };
  };

  /* Build one Verlet elastic loose thread anchored off left (-1) or right (+1) edge */
  const makeThread = (side, recoil) => {
    const N = 22, mobile = W < 760;
    const ax = side < 0 ? -10 : W + 10;
    const ay = mobile
      ? (side < 0 ? Math.max(128, (76 + zone.cy - zone.ry) * .52) : Math.min(H - 64, (H + zone.cy + zone.ry) * .5))
      : zone.cy + side * 12;
    const span = mobile ? W * .4 : Math.max(150, Math.min(W * .32, zone.cx - zone.rx - 18));
    const seg = span / (N - 1);
    const pts = [];
    for (let i = 0; i < N; i++) {
      const u = i / (N - 1);
      const x = ax - side * seg * i;
      const sag = Math.sin(u * Math.PI * 1.1) * (mobile ? 16 : 28) * (side < 0 ? 1 : -1);
      const y = ay + sag;
      const pull = recoil && !calm.matches ? -side * u * u * 20 : 0;
      pts.push({ x: x + pull, y, ox: x + pull * .9, oy: y });
    }
    return { side, ax, ay, seg, pts, ret: 0 };
  };

  const buildScene = () => {
    measureZone();
    dust.length = 0;
    const dn = W < 760 ? 26 : 52;
    for (let i = 0; i < dn; i++) {
      const s1 = Math.sin(i * 127.1 + 311.7) * 43758.5453;
      const s2 = Math.sin(i * 269.5 + 183.3) * 43758.5453;
      const s3 = Math.sin(i * 419.2 + 97.1) * 43758.5453;
      dust.push({
        x: (s1 - Math.floor(s1)) * W, y: (s2 - Math.floor(s2)) * H,
        z: .22 + (s3 - Math.floor(s3)) * .45, r: 1 + (i % 3) * .5,
        ox: 0, oy: 0, vx: 0, vy: 0, phase: i * .9
      });
    }

    joined = null; setBadge(false);
    threads.length = 0;
    threads.push(makeThread(-1, elapsed < .05), makeThread(1, elapsed < .05));

    nodes.length = 0;
    const mobile = W < 760, count = mobile ? 8 : 14;
    const topLim = mobile ? 72 : 84;
    for (let i = 0; i < count; i++) {
      const z = .7 + (i % 5) * .12;
      let x, y, ang;
      if (mobile) {
        const topRow = i < 4, k = topRow ? i : i - 4;
        x = (k + .5) * (W / 4);
        y = topRow ? (topLim + zone.cy - zone.ry) * .5 + (k % 2 ? -14 : 14) : (zone.cy + zone.ry + H) * .5 + (k % 2 ? -14 : 14);
        ang = topRow ? 0 : Math.PI;
      } else {
        ang = (i / count) * TAU - Math.PI / 2 + (i % 2 ? .14 : -.1);
        const rx = Math.max(zone.rx + 48, W * .41);
        const ry = Math.max(zone.ry + 36, (H - topLim) * .4);
        x = lim(zone.cx + Math.cos(ang) * rx * (i % 2 ? 1.08 : .94), 24, W - 24);
        y = lim(zone.cy + Math.sin(ang) * ry * (i % 2 ? 1.06 : .94), topLim + 20, H - 24);
      }
      const spd = 12 + (i % 5) * 4, tang = ang + Math.PI / 2;
      nodes.push({
        x, y, z, r: 4.5 + (i % 3) * 2,
        kind: i % 3,
        vx: Math.cos(tang) * spd, vy: Math.sin(tang) * spd,
        phase: i * 1.31, birth: i * .04, alpha: 0
      });
    }

    if (!calm.matches && elapsed < .05) spawnSpark(zone.cx, zone.cy, 1, 0, 1.1);
    ready = true;
  };

  /* Connect both snapped threads into one unbroken elastic cord spanning left-to-right! */
  const connectThreads = (jx, jy) => {
    const left = threads[0], right = threads[1];
    const N = 39;
    const pts = [];
    for (let i = 0; i < N; i++) {
      let src;
      if (i < left.pts.length) src = left.pts[i];
      else {
        const ri = right.pts.length - 1 - (i - left.pts.length + 1);
        src = right.pts[lim(ri, 0, right.pts.length - 1)];
      }
      pts.push({ x: src.x, y: src.y, ox: src.x, oy: src.y });
    }
    const mid = Math.floor(N / 2);
    pts[mid].x = jx; pts[mid].y = jy; pts[mid].ox = jx; pts[mid].oy = jy;
    const dist = Math.hypot(right.ax - left.ax, right.ay - left.ay);
    joined = {
      pts, seg: (dist * 1.03) / (N - 1),
      ax0: left.ax, ay0: left.ay, ax1: right.ax, ay1: right.ay,
      pulse: 0
    };
    drag = null; hotThread = -1; canvas.style.cursor = '';
    setBadge(true);
    spawnShockwave(jx, jy, true);
    spawnSpark(jx, jy, 1, 0, 1.35);
    stage.wake();
  };

  /* Snap the connected cord back apart if the user pulls it sharply beyond tension limit */
  const snapJoined = (atIdx, sx, sy) => {
    const pts = joined.pts, N = pts.length;
    const left = makeThread(-1, false), right = makeThread(1, false);
    for (let i = 0; i < left.pts.length; i++) {
      const k = Math.min(atIdx, Math.round((i / (left.pts.length - 1)) * atIdx));
      left.pts[i].x = pts[k].x; left.pts[i].y = pts[k].y;
      left.pts[i].ox = pts[k].x + (i / left.pts.length) * 3.5; left.pts[i].oy = pts[k].y;
    }
    for (let i = 0; i < right.pts.length; i++) {
      const k = Math.max(atIdx, Math.round(N - 1 - (i / (right.pts.length - 1)) * (N - 1 - atIdx)));
      right.pts[i].x = pts[k].x; right.pts[i].y = pts[k].y;
      right.pts[i].ox = pts[k].x - (i / right.pts.length) * 3.5; right.pts[i].oy = pts[k].y;
    }
    threads.length = 0; threads.push(left, right);
    joined = null; drag = null; hotThread = -1; canvas.style.cursor = '';
    setBadge(false);
    spawnShockwave(sx, sy, false);
    spawnSpark(sx, sy, 0, 1, 1.25);
    stage.wake();
  };

  const spawnSpark = (x, y, nx, ny, power) => {
    /* untested: more sparks at once than a hand makes */ if (sparks.length > 16) sparks.shift();
    const rays = [];
    for (let k = 0; k < 8; k++) {
      const ang = Math.atan2(ny, nx) + (k / 8) * TAU + (k % 2 ? .18 : -.18);
      const spd = (50 + (k % 3) * 32) * power;
      rays.push({ dx: Math.cos(ang) * spd, dy: Math.sin(ang) * spd, len: 5 + (k % 2) * 4 });
    }
    sparks.push({ x, y, u: 0, r: 14 + 22 * power, rays });
  };

  const spawnShockwave = (x, y, leaf) => {
    ripples.push({ x, y, u: 0, max: 260, w: 1.8, delay: 0, leaf: !!leaf });
    ripples.push({ x, y, u: 0, max: 190, w: 1.1, delay: .08, leaf: !!leaf });
    for (const m of dust) {
      const dx = m.x - x, dy = m.y - y, d = Math.hypot(dx, dy);
      if (d > 1 && d < 320) {
        const f = (1 - d / 320) * 150;
        m.vx += (dx / d) * f; m.vy += (dy / d) * f;
      }
    }
    const list = joined ? [{ pts: joined.pts, closed: true }] : threads;
    for (const th of list) {
      const end = th.closed ? th.pts.length - 1 : th.pts.length;
      for (let i = 1; i < end; i++) {
        const p = th.pts[i], dx = p.x - x, dy = p.y - y, d = Math.hypot(dx, dy);
        if (d > 1 && d < 280) {
          const f = (1 - d / 280) * 6;
          p.x += (dx / d) * f; p.y += (dy / d) * f;
        }
      }
    }
    for (const n of nodes) {
      const dx = n.x - x, dy = n.y - y, d = Math.hypot(dx, dy);
      if (d > 1 && d < 320) {
        const f = (1 - d / 320) * 180;
        n.vx += (dx / d) * f; n.vy += (dy / d) * f;
      }
    }
  };

  const clampInView = p => {
    const topLim = W < 760 ? 74 : 86;
    p.x = lim(p.x, 14, W - 14);
    p.y = lim(p.y, topLim, H - 14);
  };

  const stepJoined = (dt, still) => {
    const J = joined, pts = J.pts, N = pts.length;
    if (J.pulse < 1) J.pulse = Math.min(1, J.pulse + dt / 1.1);
    if (still) return;

    const damp = Math.pow(.985, dt * 60);
    for (let i = 1; i < N - 1; i++) {
      const p = pts[i];
      if (drag && drag.joined && drag.idx === i) {
        p.ox = p.x; p.oy = p.y; p.x = drag.x; p.y = drag.y;
        /* Check if user yanks the connected string far enough to snap it back apart */
        const restY = J.ay0 + (J.ay1 - J.ay0) * (i / (N - 1));
        if (Math.abs(p.y - restY) > Math.max(240, H * .34)) { snapJoined(i, p.x, p.y); return; }
        continue;
      }
      const vx = (p.x - p.ox) * damp, vy = (p.y - p.oy) * damp;
      p.ox = p.x; p.oy = p.y;
      const u = i / (N - 1);
      p.x += vx;
      p.y += vy + Math.sin(elapsed * 1.1 + u * Math.PI * 2) * 10 * dt * dt;

      /* Strum gently with pointer velocity when swiping across the restored cord */
      if (pointer && !drag && pointer.sp > 2) {
        const d = Math.hypot(p.x - pointer.x, p.y - pointer.y);
        if (d < 54) {
          const f = (1 - d / 54) * .16;
          p.x += lim(pointer.vx * f, -3.5, 3.5);
          p.y += lim(pointer.vy * f, -3.5, 3.5);
        }
      }
    }

    for (let iter = 0; iter < 10; iter++) {
      pts[0].x = J.ax0; pts[0].y = J.ay0;
      pts[N - 1].x = J.ax1; pts[N - 1].y = J.ay1;
      for (let i = 1; i < N - 1; i++) {
        if (drag && drag.joined && drag.idx === i) continue;
        const p = pts[i], mx = (pts[i - 1].x + pts[i + 1].x) * .5, my = (pts[i - 1].y + pts[i + 1].y) * .5;
        p.x += (mx - p.x) * .14; p.y += (my - p.y) * .14;
      }
      for (let i = 0; i < N - 1; i++) {
        const a = pts[i], b = pts[i + 1];
        const dx = b.x - a.x, dy = b.y - a.y, d = Math.hypot(dx, dy) || /* untested: two at the same place */ .001;
        const diff = (d - J.seg) / d;
        const aPin = i === 0 || (drag && drag.joined && drag.idx === i);
        const bPin = i + 1 === N - 1 || (drag && drag.joined && drag.idx === i + 1);
        if (aPin) { b.x -= dx * diff; b.y -= dy * diff; }
        else if (bPin) { a.x += dx * diff; a.y += dy * diff; }
        else { a.x += dx * diff * .5; a.y += dy * diff * .5; b.x -= dx * diff * .5; b.y -= dy * diff * .5; }
      }
      for (let i = 1; i < N - 1; i++) clampInView(pts[i]);
    }
  };

  const stepThreads = (dt, still) => {
    if (joined) { stepJoined(dt, still); return; }
    const stepDamp = Math.pow(.982, dt * 60);

    for (let ti = 0; ti < threads.length; ti++) {
      const th = threads[ti], pts = th.pts, N = pts.length;
      const isDragged = drag && !drag.joined && drag.ti === ti;
      const isHot = hotThread === ti || isDragged;
      th.ret += ((isHot ? 1 : 0) - th.ret) * (still ? 1 : Math.min(1, dt * 14));
      if (still) continue;

      /* While user drags the OTHER cable close by, this loose tip magnetically reaches out to meet it! */
      const otherDragged = drag && !drag.joined && drag.ti !== ti;
      const otherTip = otherDragged ? threads[drag.ti].pts[threads[drag.ti].pts.length - 1] : null;

      /* Elastic stretch allowance when actively dragged so both cables can always reach across any viewport */
      let segLen = th.seg;
      if (isDragged) {
        const spanNow = Math.hypot(drag.x - th.ax, drag.y - th.ay);
        segLen = Math.max(th.seg, Math.min(th.seg * 2.2, (spanNow * 1.04) / (N - 1)));
      }

      for (let i = 1; i < N; i++) {
        const p = pts[i];
        if (isDragged && drag.idx === i) {
          p.ox = p.x; p.oy = p.y; p.x = drag.x; p.y = drag.y; continue;
        }
        const vx = (p.x - p.ox) * stepDamp, vy = (p.y - p.oy) * stepDamp;
        p.ox = p.x; p.oy = p.y;
        const u = i / (N - 1);
        const swayY = Math.sin(elapsed * 1.15 + u * 2.6 + th.side) * 18 * dt * dt;
        const swayX = -th.side * 16 * dt * dt;
        p.x += vx + swayX;
        p.y += vy + swayY;

        /* Gentle magnetic reach at the loose tip toward cursor or incoming dragged cable (NEVER pushes away!) */
        if (i >= N - 4) {
          const w = (i - (N - 5)) / 4;
          if (otherTip) {
            const dx = otherTip.x - p.x, dy = otherTip.y - p.y, d = Math.hypot(dx, dy);
            if (d > 4 && d < 320) {
              const pull = (1 - d / 320) * 1.65 * w;
              p.x += (dx / d) * pull; p.y += (dy / d) * pull;
            }
          } else if (pointer && !drag) {
            const dx = pointer.x - p.x, dy = pointer.y - p.y, d = Math.hypot(dx, dy);
            if (d > 10 && d < 110) {
              const pull = (1 - d / 110) * .42 * w;
              p.x += (dx / d) * pull; p.y += (dy / d) * pull;
            }
          }
        } else if (pointer && !drag && pointer.sp > 3) {
          /* Subtle silk strum along mid-cable when swiping swiftly across it */
          const d = Math.hypot(p.x - pointer.x, p.y - pointer.y);
          if (d < 46) {
            const f = (1 - d / 46) * .12;
            p.x += lim(pointer.vx * f, -2.5, 2.5);
            p.y += lim(pointer.vy * f, -2.5, 2.5);
          }
        }
      }

      /* Distance & smooth calligraphic bending constraints */
      for (let iter = 0; iter < 8; iter++) {
        pts[0].x = th.ax; pts[0].y = th.ay;
        for (let i = 1; i < N - 1; i++) {
          if (isDragged && drag.idx === i) continue;
          const p = pts[i], mx = (pts[i - 1].x + pts[i + 1].x) * .5, my = (pts[i - 1].y + pts[i + 1].y) * .5;
          p.x += (mx - p.x) * .16; p.y += (my - p.y) * .16;
        }
        for (let i = 0; i < N - 1; i++) {
          const a = pts[i], b = pts[i + 1];
          /* untested: two points are never in the very same place, but nobody divides by nothing */
          const dx = b.x - a.x, dy = b.y - a.y, d = Math.hypot(dx, dy) || .001;
          const diff = (d - segLen) / d;
          const aPin = i === 0 || (isDragged && drag.idx === i);
          const bPin = isDragged && drag.idx === i + 1;
          /* untested: only when the hand has the point beside the nail */
          if (aPin && bPin) continue;
          if (aPin) { b.x -= dx * diff; b.y -= dy * diff; }
          else if (bPin) { a.x += dx * diff; a.y += dy * diff; }
          else { a.x += dx * diff * .5; a.y += dy * diff * .5; b.x -= dx * diff * .5; b.y -= dy * diff * .5; }
        }
        /* Keep every free node strictly inside viewport bounds (never drifts off-screen!) */
        for (let i = 1; i < N; i++) {
          if (isDragged && drag.idx === i) continue;
          clampInView(pts[i]);
          /* Gently steer resting cables outside the central text ellipse unless dragged or reaching to connect */
          if (!drag) {
            const p = pts[i], dx = p.x - zone.cx, dy = p.y - zone.cy;
            const ex = zone.rx + 18, ey = zone.ry + 16;
            const u = Math.hypot(dx / ex, dy / ey);
            if (u < 1 && u > .001) {
              const push = Math.min((1 - u) * .25, .07);
              p.x += (dx / u) * push; p.y += (dy / u) * push;
            }
          }
        }
      }
    }

    /* Check live snap-connection when dragging one tip close to the other! */
    if (drag && !drag.joined && threads.length === 2) {
      const t0 = threads[0].pts[threads[0].pts.length - 1], t1 = threads[1].pts[threads[1].pts.length - 1];
      if (Math.hypot(t1.x - t0.x, t1.y - t0.y) < 34) {
        connectThreads((t0.x + t1.x) / 2, (t0.y + t1.y) / 2);
      }
    }
  };

  const drawCurve = (g, pts, offY) => {
    const N = pts.length;
    g.beginPath();
    g.moveTo(pts[0].x, pts[0].y + offY);
    for (let i = 1; i < N - 1; i++) {
      const mx = (pts[i].x + pts[i + 1].x) / 2, my = (pts[i].y + pts[i + 1].y) / 2 + offY;
      g.quadraticCurveTo(pts[i].x, pts[i].y + offY, mx, my);
    }
    g.lineTo(pts[N - 1].x, pts[N - 1].y + offY);
    g.stroke();
  };

  /* Main 60/120Hz render loop */
  const stage = new Flat(canvas, (g, w, h, t, dt) => {
    if (!ready || Math.abs(w - W) > 2 || Math.abs(h - H) > 2) { W = w; H = h; buildScene(); }
    const P = Flat.P, still = calm.matches;
    elapsed += dt;

    /* Decay pointer velocity cleanly each frame */
    if (pointer) { pointer.vx *= .65; pointer.vy *= .65; pointer.sp = Math.hypot(pointer.vx, pointer.vy); }

    /* 1. Spring-damped 2.5D camera parallax */
    const tcx = pointer && !still ? ((pointer.x / W) - .5) * -26 : 0;
    const tcy = pointer && !still ? ((pointer.y / H) - .5) * -18 : 0;
    camVX += ((tcx - camX) * 46 - camVX * 10) * dt;
    camVY += ((tcy - camY) * 46 - camVY * 10) * dt;
    camX += camVX * dt; camY += camVY * dt;

    if (knot && !still) {
      const floatY = Math.sin(elapsed * 1.4) * 3.5;
      knot.style.transform = `translate3d(${(camX * -.22).toFixed(2)}px, ${(camY * -.22 + floatY).toFixed(2)}px, 0)`;
    }

    /* 2. Step Verlet threads & drifting disconnected nodes */
    stepThreads(dt, still);

    const topLim = W < 760 ? 68 : 80;
    for (const n of nodes) {
      n.alpha = still ? 1 : clamp((elapsed - n.birth) / .5);
      if (still) continue;
      n.vx += Math.cos(elapsed * .4 + n.phase) * 8 * dt;
      n.vy += Math.sin(elapsed * .35 + n.phase * 1.2) * 8 * dt;
      const damp = Math.exp(-dt * .45);
      n.vx *= damp; n.vy *= damp;
      n.x += n.vx * dt; n.y += n.vy * dt;

      const dx = n.x - zone.cx, dy = n.y - zone.cy;
      if (W < 760) {
        const limY = zone.ry + n.r + 12;
        if (Math.abs(dy) < limY) {
          const sy = dy >= 0 ? 1 : -1;
          n.y += sy * Math.min((limY - Math.abs(dy)) * .35, 6);
          if (n.vy * sy < 0) n.vy -= 1.5 * n.vy * sy * sy;
        }
      } else {
        const ex = zone.rx + n.r + 18, ey = zone.ry + n.r + 14;
        const u = Math.hypot(dx / ex, dy / ey);
        if (u < 1 && u > .001) {
          /* untested: u > .001 leaves the middle out already */
          const gx = dx / (ex * ex), gy = dy / (ey * ey), gl = Math.hypot(gx, gy) || 1;
          const nx = gx / gl, ny = gy / gl;
          n.x += nx * Math.min((1 - u) * 30, 5); n.y += ny * Math.min((1 - u) * 30, 5);
          const vn = n.vx * nx + n.vy * ny;
          if (vn < 0) { n.vx -= 1.5 * vn * nx; n.vy -= 1.5 * vn * ny; }
        }
      }
      /* untested: whether a figure drifts as far as this side is chance */
      if (n.x < 18) { n.x = 18; if (n.vx < 0) n.vx = -n.vx * .8; }
      else if (n.x > W - 18) { n.x = W - 18; if (n.vx > 0) n.vx = -n.vx * .8; }
      if (n.y < topLim + 14) { n.y = topLim + 14; if (n.vy < 0) n.vy = -n.vy * .8; }
      /* untested: and this one */
      else if (n.y > H - 18) { n.y = H - 18; if (n.vy > 0) n.vy = -n.vy * .8; }
    }

    /* 3. Fractured Architectural Orrery + subtle giant 404 blueprint watermark */
    const ocx = zone.cx + camX * .24, ocy = zone.cy + camY * .24;
    const minDim = Math.min(W, H);
    g.save();
    g.fillStyle = P.ink; g.strokeStyle = P.ink;

    const wmSize = Math.round(Math.min(W * .34, H * .44, 420));
    g.globalAlpha = .038;
    /* untested: every sheet of styles names its font */
    g.font = `800 ${wmSize}px ${getComputedStyle(document.documentElement).getPropertyValue('--font') || 'sans-serif'}`;
    g.textAlign = 'center'; g.textBaseline = 'middle';
    g.fillText('404', ocx, ocy + wmSize * .03);

    const rMax = Math.max(zone.rx * 1.7, minDim * .58);
    g.globalAlpha = .05; g.lineWidth = 1;
    g.setLineDash([6, 10]);
    g.beginPath();
    g.moveTo(ocx - rMax, ocy); g.lineTo(ocx - zone.rx * .9, ocy);
    g.moveTo(ocx + zone.rx * .9, ocy); g.lineTo(ocx + rMax, ocy);
    g.moveTo(ocx, ocy - rMax); g.lineTo(ocx, ocy - zone.ry * 1.1);
    g.moveTo(ocx, ocy + zone.ry * 1.1); g.lineTo(ocx, ocy + rMax);
    g.stroke();
    g.setLineDash([]);

    const rings = [
      { r: Math.max(zone.rx * .96, minDim * .3),  spd:  .016, segs: 3, gap: joined ? .1 : .38, a: .09, ox: joined ? 0 : -8, oy: joined ? 0 : -4 },
      { r: Math.max(zone.rx * 1.32, minDim * .45), spd: -.012, segs: 4, gap: joined ? .09 : .32, a: .07, ox: joined ? 0 :  6, oy: joined ? 0 :  5 },
      { r: Math.max(zone.rx * 1.68, minDim * .6),  spd:  .008, segs: 5, gap: joined ? .08 : .26, a: .05, ox: joined ? 0 : -4, oy: joined ? 0 :  7 }
    ];
    for (const rg of rings) {
      const rot = still ? 0 : elapsed * rg.spd;
      const rx0 = ocx + rg.ox, ry0 = ocy + rg.oy;
      g.globalAlpha = rg.a; g.lineWidth = 1;
      const step = TAU / rg.segs;
      for (let k = 0; k < rg.segs; k++) {
        const a0 = rot + k * step + rg.gap, a1 = rot + (k + 1) * step - rg.gap;
        g.beginPath(); g.arc(rx0, ry0, rg.r, a0, a1); g.stroke();
        for (const a of [a0, a1]) {
          const c = Math.cos(a), s = Math.sin(a);
          g.beginPath();
          g.moveTo(rx0 + c * (rg.r - 4), ry0 + s * (rg.r - 4));
          g.lineTo(rx0 + c * (rg.r + 4), ry0 + s * (rg.r + 4));
          g.stroke();
        }
      }
    }

    for (const m of dust) {
      if (!still) {
        m.vx += -m.ox * 6 * dt; m.vy += -m.oy * 6 * dt;
        const md = Math.exp(-dt * 3.5);
        m.vx *= md; m.vy *= md;
        m.ox += m.vx * dt; m.oy += m.vy * dt;
      }
      const mx = m.x + m.ox + camX * m.z + (still ? 0 : Math.cos(elapsed * .24 + m.phase) * 4);
      const my = m.y + m.oy + camY * m.z + (still ? 0 : Math.sin(elapsed * .22 + m.phase) * 4);
      const ex = Math.min(1, Math.hypot(m.ox, m.oy) / 22);
      g.globalAlpha = (.09 + .16 * ex) * (.6 + .4 * Math.sin(elapsed * .9 + m.phase));
      g.beginPath(); g.arc(mx, my, m.r + ex * .8, 0, TAU); g.fill();
    }
    g.restore();

    /* 4. Disconnected nodes + links (solid when thread is reconnected, broken when snapped!) */
    g.save();
    const maxD = Math.min(W, H) * .32;
    for (let a = 0; a < nodes.length; a++) {
      const A = nodes[a]; if (A.alpha < .05) continue;
      const ax = A.x + camX * A.z * .8, ay = A.y + camY * A.z * .8;
      for (let b = a + 1; b < nodes.length; b++) {
        const B = nodes[b]; if (B.alpha < .05) continue;
        const bx = B.x + camX * B.z * .8, by = B.y + camY * B.z * .8;
        const d = Math.hypot(bx - ax, by - ay);
        if (d > maxD) continue;
        const k = (1 - d / maxD) * Math.min(A.alpha, B.alpha);
        g.strokeStyle = P.ink; g.globalAlpha = (joined ? .2 : .16) * k; g.lineWidth = 1;
        if (joined) {
          g.setLineDash([]);
          g.beginPath(); g.moveTo(ax, ay); g.lineTo(bx, by); g.stroke();
        } else {
          g.setLineDash([3, 6]);
          g.beginPath();
          g.moveTo(ax, ay); g.lineTo(ax + (bx - ax) * .38, ay + (by - ay) * .38);
          g.moveTo(bx, by); g.lineTo(bx + (ax - bx) * .38, by + (ay - by) * .38);
          g.stroke();
        }
      }
    }
    g.setLineDash([]);

    for (const n of nodes) {
      if (n.alpha < .02) continue;
      const nx = n.x + camX * n.z * .8, ny = n.y + camY * n.z * .8;
      g.globalAlpha = .5 * n.alpha;
      if (n.kind === 1) {
        g.save(); g.translate(nx, ny); g.rotate(Math.PI / 4);
        g.fillStyle = joined ? P.leaf : P.red;
        g.fillRect(-n.r * .65, -n.r * .65, n.r * 1.3, n.r * 1.3);
        g.restore();
      } else if (n.kind === 0) {
        g.strokeStyle = P.ink; g.lineWidth = 1.6;
        g.beginPath(); g.arc(nx, ny, n.r, 0, TAU); g.stroke();
      } else {
        g.fillStyle = P.ink;
        g.beginPath(); g.arc(nx, ny, n.r * .6, 0, TAU); g.fill();
      }
    }
    g.restore();

    /* 5. Live Verlet Threads (either connected green unbroken cord OR two snapped red loose threads) */
    g.save();
    g.lineCap = 'round'; g.lineJoin = 'round';
    if (joined) {
      const pts = joined.pts, mid = pts[Math.floor(pts.length / 2)];
      g.strokeStyle = P.leaf; g.lineWidth = 3.2; g.globalAlpha = .92;
      drawCurve(g, pts, 0);

      /* Splice knot bead in the center */
      g.globalAlpha = .95; g.fillStyle = P.ink;
      g.beginPath(); g.arc(mid.x, mid.y, 4.5, 0, TAU); g.fill();
      g.fillStyle = P.leaf;
      g.beginPath(); g.arc(mid.x, mid.y, 2.2, 0, TAU); g.fill();

      /* Twin traveling light pulses racing outward from the splice after connection */
      if (joined.pulse < 1 && !still) {
        const half = Math.floor(pts.length / 2);
        const off = Math.round(joined.pulse * half);
        g.fillStyle = P.ink; g.globalAlpha = (1 - joined.pulse) * .9;
        for (const idx of [Math.max(0, half - off), Math.min(pts.length - 1, half + off)]) {
          g.beginPath(); g.arc(pts[idx].x, pts[idx].y, 4.5, 0, TAU); g.fill();
        }
      }
    } else {
      for (let ti = 0; ti < threads.length; ti++) {
        const th = threads[ti], pts = th.pts, N = pts.length;
        const tip = pts[N - 1], prev = pts[N - 2];

        g.strokeStyle = P.red; g.lineWidth = 3.2; g.globalAlpha = .88;
        drawCurve(g, pts, 0);

        const ang = Math.atan2(tip.y - prev.y, tip.x - prev.x);
        g.globalAlpha = .95; g.fillStyle = P.ink;
        g.beginPath(); g.arc(tip.x, tip.y, 5.5, 0, TAU); g.fill();
        g.fillStyle = P.red;
        g.beginPath(); g.arc(tip.x, tip.y, 2.5, 0, TAU); g.fill();

        g.strokeStyle = P.red; g.lineWidth = 1.4; g.globalAlpha = .55;
        for (const da of [-.55, 0, .55]) {
          const a = ang + da, c = Math.cos(a), s = Math.sin(a);
          g.beginPath();
          g.moveTo(tip.x + c * 10, tip.y + s * 10);
          g.lineTo(tip.x + c * 17, tip.y + s * 17);
          g.stroke();
        }

        if (th.ret > .02) {
          const rr = 16, rRot = still ? 0 : elapsed * 1.1;
          g.strokeStyle = P.ink; g.lineWidth = 1.6; g.globalAlpha = .72 * th.ret;
          for (let k = 0; k < 2; k++) {
            g.beginPath(); g.arc(tip.x, tip.y, rr, rRot + k * Math.PI + .4, rRot + (k + 1) * Math.PI - .4); g.stroke();
          }
        }
      }

      /* Live reconnection spark bridge when the two loose tips approach each other */
      if (threads.length === 2) {
        const t0 = threads[0].pts[threads[0].pts.length - 1], t1 = threads[1].pts[threads[1].pts.length - 1];
        const d = Math.hypot(t1.x - t0.x, t1.y - t0.y);
        if (d < 260 && d > 4) {
          const k = 1 - d / 260;
          g.strokeStyle = d < 90 ? P.leaf : P.red;
          g.lineWidth = 1.8; g.globalAlpha = .72 * k;
          g.setLineDash([5, 5]);
          g.beginPath(); g.moveTo(t0.x, t0.y); g.lineTo(t1.x, t1.y); g.stroke();
          g.setLineDash([]);
          const u = (elapsed * 2.6) % 1;
          g.fillStyle = P.ink; g.globalAlpha = .9 * k;
          g.beginPath(); g.arc(t0.x + (t1.x - t0.x) * u, t0.y + (t1.y - t0.y) * u, 2.8, 0, TAU); g.fill();
        }
      }
    }
    g.restore();

    /* 6. Dual-ring shockwaves & geometric sparks */
    g.save();
    for (let i = sparks.length - 1; i >= 0; i--) {
      const sp = sparks[i]; sp.u += dt / .46;
      if (sp.u >= 1) { sparks.splice(i, 1); continue; }
      const ease = 1 - (1 - sp.u) ** 3, fade = 1 - sp.u;
      g.strokeStyle = joined ? P.leaf : P.ink;
      g.globalAlpha = fade * .52; g.lineWidth = 1.4;
      g.beginPath(); g.arc(sp.x, sp.y, 4 + ease * sp.r, 0, TAU); g.stroke();
      for (const r of sp.rays) {
        const px = sp.x + r.dx * ease * .45, py = sp.y + r.dy * ease * .45;
        /* untested: a ray always has a direction */
        const len = r.len * fade, d = Math.hypot(r.dx, r.dy) || 1;
        g.beginPath(); g.moveTo(px, py); g.lineTo(px + (r.dx / d) * len, py + (r.dy / d) * len); g.stroke();
      }
    }
    for (let i = ripples.length - 1; i >= 0; i--) {
      const rp = ripples[i];
      if (rp.delay > 0) { rp.delay -= dt; continue; }
      rp.u += dt / .72;
      if (rp.u >= 1) { ripples.splice(i, 1); continue; }
      const ease = 1 - (1 - rp.u) ** 3;
      g.strokeStyle = rp.leaf ? P.leaf : P.ink;
      g.globalAlpha = (1 - rp.u) * .36; g.lineWidth = rp.w;
      g.beginPath(); g.arc(rp.x, rp.y, 10 + ease * rp.max, 0, TAU); g.stroke();
    }
    g.restore();

    return !still || ripples.length > 0 || sparks.length > 0;
  }, () => { measureZone(); });

  /* Pointer controls: grab/connect loose threads, strum/pull connected cord, or click empty space */
  const posOf = e => { const r = canvas.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; };
  const hitThread = p => {
    if (joined) {
      let best = null, bestD = 26;
      for (let i = 3; i < joined.pts.length - 3; i++) {
        const d = Math.hypot(p.x - joined.pts[i].x, p.y - joined.pts[i].y);
        if (d < bestD) { bestD = d; best = { joined: true, idx: i }; }
      }
      return best;
    }
    let best = null, bestD = 38;
    for (let ti = 0; ti < threads.length; ti++) {
      const pts = threads[ti].pts;
      for (let i = pts.length - 1; i >= 4; i--) {
        const d = Math.hypot(p.x - pts[i].x, p.y - pts[i].y);
        const rad = i === pts.length - 1 ? 38 : 22;
        if (d < rad && d < bestD) { bestD = d; best = { joined: false, ti, idx: i }; }
      }
    }
    return best;
  };

  canvas.addEventListener('pointerdown', e => {
    if (e.button) return;
    const p = posOf(e), hit = hitThread(p);
    if (!hit) {
      spawnShockwave(p.x, p.y, !!joined);
      stage.wake(); return;
    }
    drag = { ...hit, x: p.x, y: p.y };
    if (!hit.joined) hotThread = hit.ti;
    canvas.setPointerCapture(e.pointerId);
    canvas.style.cursor = 'grabbing';
    if (e.pointerType === 'mouse') e.preventDefault();
    stage.wake();
  });

  canvas.addEventListener('pointermove', e => {
    const p = posOf(e);
    if (pointer) {
      const vx = p.x - pointer.x, vy = p.y - pointer.y;
      pointer = { x: p.x, y: p.y, vx, vy, sp: Math.hypot(vx, vy) };
    } else {
      pointer = { x: p.x, y: p.y, vx: 0, vy: 0, sp: 0 };
    }
    if (drag) { drag.x = p.x; drag.y = p.y; stage.wake(); return; }
    if (!Flat.moved() || e.pointerType !== 'mouse') return;
    const hit = hitThread(p);
    const next = hit && !hit.joined ? hit.ti : -1;
    canvas.style.cursor = hit ? 'grab' : '';
    if (next !== hotThread) { hotThread = next; stage.wake(); }
  });

  const release = () => {
    if (!drag) return;
    if (!drag.joined && threads.length === 2) {
      const t0 = threads[0].pts[threads[0].pts.length - 1], t1 = threads[1].pts[threads[1].pts.length - 1];
      if (Math.hypot(t1.x - t0.x, t1.y - t0.y) < 62) {
        connectThreads((t0.x + t1.x) / 2, (t0.y + t1.y) / 2);
        return;
      }
      const th = threads[drag.ti], tip = th.pts[th.pts.length - 1];
      spawnSpark(tip.x, tip.y, th.side, 0, .9);
    }
    drag = null;
    canvas.style.cursor = hotThread >= 0 ? 'grab' : '';
    stage.wake();
  };
  canvas.addEventListener('pointerup', release);
  canvas.addEventListener('pointercancel', release);
  canvas.addEventListener('pointerleave', () => { if (!drag) { pointer = null; hotThread = -1; canvas.style.cursor = ''; } });
  window.__lost = { get tips() { return threads.map(t => t.pts.at(-1)); }, get cord() { return joined?.pts ?? null; }, get rings() { return ripples.length; } };
  new ResizeObserver(measureZone).observe(core);
  onTheme(() => stage.wake());
})();
