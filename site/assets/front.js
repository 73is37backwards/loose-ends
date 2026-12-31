/* The front door: a 2.5D interactive mathematical orrery and physics gallery of cohesive 3D sculptures.
   Features: spring-damped parallax, radial bloom entrance, architectural orrery backdrop & reactive dust,
   velocity comet trails, curved field-constellation arcs with traveling signal pulses, dual-arc targeting
   reticle, sanctuary-aware hover preview, elastic collision sparks, sanctuary bounce arcs, drag-and-fling
   with elastic tether, empty-space dual shockwaves, and press-and-hold gravity vortex with slingshot release. */
(function () {
  'use strict';
  const root = document.getElementById('opening'), canvas = document.getElementById('field');
  if (!root || !canvas || !window.Flat) return;
  /* untested: the builder writes the data, and an old browser may read no pixels */
  let DATA; try { DATA = JSON.parse(root.dataset.front || '[]'); } catch { return; }
  if (!DATA.length) return;

  const { calm, isDark, onTheme } = Shell, { clamp, TAU } = Flat;
  const lim = (x, lo, hi) => x < lo ? lo : x > hi ? hi : x;
  const core = root.querySelector('.opening-core'), tip = root.querySelector('.front-tip');
  const tipMeta = document.createElement('span'), tipMark = document.createElement('span'), tipSub = document.createElement('span'), tipQ = document.createElement('span');
  tipMeta.className = 'front-tip-meta'; tipMark.className = 'mark'; tipQ.className = 'front-tip-q';
  tipMeta.append(tipMark, tipSub); tip.append(tipMeta, tipQ);

  const imgs = DATA.map(() => ({ img: null, ready: false, cx: 0, cy: 0, vr: .39 }));
  /* Surgically strip the pre-baked translucent black floor shadow (vec4(0,0,0,a) from solid.js)
     so every floating 3D sculpture rotates cleanly without a shadow spinning alongside it,
     then measure its exact shadow-free visual centroid and circular radius. */
  const prepareImg = im => {
    const Wp = 256, Hp = 240;
    const c = document.createElement('canvas'); c.width = Wp; c.height = Hp;
    const g = c.getContext('2d', { willReadFrequently: true });
    try {
      g.drawImage(im, 0, 0, Wp, Hp);
      const id = g.getImageData(0, 0, Wp, Hp), D = id.data;
      let sx = 0, sy = 0, n = 0;
      const pts = [];
      for (let y = 0; y < Hp; y++) {
        for (let x = 0; x < Wp; x++) {
          const i = (y * Wp + x) * 4;
          let a = D[i + 3];
          if (!a) continue;
          const m = Math.max(D[i], D[i + 1], D[i + 2]);
          /* Floor shadow is pure black (m < 36) with partial alpha (a < 236); solid geometry is opaque or colored */
          if (a < 236 && m < 36) {
            const kA = clamp((a - 196) / 40), kC = clamp((m - 18) / 18);
            a = Math.round(a * Math.max(kA, kC));
            D[i + 3] = a;
          }
          if (a >= 140) {
            sx += x; sy += y; n++;
            if ((x & 1) === 0 && (y & 1) === 0) pts.push(x, y);
          }
        }
      }
      g.putImageData(id, 0, 0);
      /* untested: every picture has something in it */
      if (!n) return { img: c, cx: 0, cy: 0, vr: .39 };
      const cx = sx / n, cy = sy / n;
      let maxR = 0;
      for (let k = 0; k < pts.length; k += 2) {
        const d = Math.hypot(pts[k] - cx, pts[k + 1] - cy);
        if (d > maxR) maxR = d;
      }
      return { img: c, cx: cx / Wp - .5, cy: cy / Hp - .5, vr: lim(maxR / Wp, .32, .48) };
    /* untested: only where a browser refuses to read a picture */
    } catch { return { img: im, cx: 0, cy: 0, vr: .39 }; }
  };
  const loadImages = () => {
    const mode = isDark() ? 'dark' : 'light';
    DATA.forEach((d, i) => {
      const im = new Image(); im.decoding = 'async';
      im.onload = () => { imgs[i] = { ready: true, ...prepareImg(im) }; if (calm.matches && imgs.every(x => x.ready)) ready = false; /* at rest nothing pushes them apart: they are placed again, now by their real sizes */ stage.wake(); };
      im.src = d[mode];
    });
  };
  const visR = b => b.r * 2.18 * (imgs[b.i]?.vr || .39);

  /* World state */
  const bodies = [], dust = [], ripples = [], sparks = [], arcs = [];
  let W = 0, H = 0, ready = false, hot = -1, lastTip = -1, elapsed = 0, tipRaf = 0;
  let drag = null, hold = null, pointer = null;
  let camX = 0, camY = 0, camVX = 0, camVY = 0;
  let pulseIdx = -1, pulseT = 0, nextPulse = 3.2;
  let zone = { cx: 0, cy: 0, rx: 240, ry: 130, hw: 240, hh: 130, l: 0, r: 0, t: 0, b: 0 };

  /* the lines of words, as boxes: the ellipse around all of them leaves out their corners */
  let words = [];
  const measureWords = rr => {
    words = [...core.children].flatMap(e => {
      const range = document.createRange(); range.selectNodeContents(e);
      return [...range.getClientRects()].filter(r => r.width > 1).map(r => ({ l: r.left - rr.left, r: r.right - rr.left, t: r.top - rr.top, b: r.bottom - rr.top }));
    });
  };
  const measureZone = () => {
    const rr = root.getBoundingClientRect(), cc = core.getBoundingClientRect();
    const mobile = W < 760;
    const l = cc.left - rr.left, t = cc.top - rr.top;
    zone = {
      cx: l + cc.width / 2, cy: t + cc.height / 2,
      rx: cc.width / 2 + 22, ry: cc.height / 2 + 16,
      hw: mobile ? W : cc.width / 2 + 22, hh: cc.height / 2 + (mobile ? 20 : 16),
      l: l - 10, r: l + cc.width + 10, t: t - 10, b: t + cc.height + 10
    };
    measureWords(rr);
  };

  const buildDust = () => {
    dust.length = 0;
    const n = W < 760 ? 28 : 54;
    for (let i = 0; i < n; i++) {
      const s1 = Math.sin(i * 127.1 + 311.7) * 43758.5453;
      const s2 = Math.sin(i * 269.5 + 183.3) * 43758.5453;
      const s3 = Math.sin(i * 419.2 + 97.1) * 43758.5453;
      dust.push({
        x: (s1 - Math.floor(s1)) * W,
        y: (s2 - Math.floor(s2)) * H,
        z: .22 + (s3 - Math.floor(s3)) * .45,
        r: 1 + (i % 3) * .55,
        ox: 0, oy: 0, vx: 0, vy: 0,
        phase: i * .9
      });
    }
  };

  const placeBodies = () => {
    measureZone();
    buildDust();
    const mobile = W < 760;
    const baseR = mobile ? Math.max(28, Math.min(36, W * .09)) : Math.max(44, Math.min(62, Math.min(W, H) * .067));
    const topLim = mobile ? 72 : 84;
    /* no more figures than there is room for around the words: on a phone each row needs its height, with the largest figure and the air that keeps it off the words, elsewhere each figure a square of three radii */
    const free = W * (H - topLim) - Math.PI * (zone.rx + 12) * (zone.ry + 12), rows = [zone.cy - zone.hh - topLim, H - zone.cy - zone.hh].map(room => room > baseR * 2.6);
    const count = Math.min(DATA.length, mobile ? 8 : Math.max(4, Math.floor(free / (baseR * 3) ** 2)));
    bodies.length = 0;

    if (mobile) {
      const topY = (topLim + (zone.cy - zone.hh)) / 2, botY = (zone.cy + zone.hh + H) / 2;
      const half = Math.ceil(count / 2);
      for (let i = 0; i < count; i++) {
        const d = DATA[i], topRow = i < half, k = topRow ? i : i - half, m = topRow ? half : count - half;
        if (!rows[topRow ? 0 : 1]) continue;
        const z = .84 + (i % 3) * .12;
        const r = baseR * (.86 + .16 * z);
        const tx = (k + .5) * (W / m), ty = (topRow ? topY : botY) + (k % 2 ? -10 : 10);
        const spd = 14 + ((i * 17) % 10), ang = (i % 2 ? 0 : Math.PI) + (i - 3) * .25;
        bodies.push({
          i, d, z, x: tx, y: ty, bx: tx, by: ty, r,
          vx: Math.cos(ang) * spd, vy: Math.sin(ang) * spd * .4,
          a: (((i * 29) % 11) - 5) * .04, av: ((i % 2) ? 1 : -1) * .05,
          sc: 1, scV: 0, vis: 1, phase: i * 1.17, birth: i * .038, alpha: 0,
          trail: [], ret: 0
        });
      }
    } else {
      for (let i = 0; i < count; i++) {
        const d = DATA[i];
        const ang = (i / count) * TAU - Math.PI / 2 + (i % 2 ? .08 : -.05);
        const z = .72 + ((i * 7) % 11) * .048; /* 0.72 .. 1.20 depth layering */
        const r = baseR * (.76 + .28 * z);
        const rx = Math.max(zone.hw + r + 26, W * .41);
        const ry = Math.max(zone.hh + r + 24, (H - topLim) * .41);
        const ring = i % 3 === 0 ? 1.12 : i % 3 === 1 ? .94 : 1.03;
        const tx = Math.max(r + 16, Math.min(W - r - 16, zone.cx + Math.cos(ang) * rx * ring));
        const ty = Math.max(topLim + r + 14, Math.min(H - r - 16, zone.cy + Math.sin(ang) * ry * ring));
        const spd = 18 + ((i * 19) % 14), tang = ang + Math.PI / 2 + (((i % 5) - 2) * .2);
        bodies.push({
          i, d, z, x: tx, y: ty, bx: tx, by: ty, r,
          vx: Math.cos(tang) * spd, vy: Math.sin(tang) * spd,
          a: (((i * 29) % 11) - 5) * .05, av: ((i % 2) ? 1 : -1) * (.045 + (i % 4) * .02),
          sc: 1, scV: 0, vis: 1, phase: i * 1.17, birth: i * .034, alpha: 0,
          trail: [], ret: 0
        });
      }
    }

    for (let k = 0; k < 28; k++) separate(true, .016);

    /* Radial spring bloom entrance (starts compressed closer to center and sweeps outward on first load) */
    if (!calm.matches && elapsed < .05) {
      for (const b of bodies) {
        const dx = b.x - zone.cx, dy = b.y - zone.cy, d = Math.hypot(dx, dy) || /* untested: exactly in the middle */ 1;
        const pull = Math.min(130, d * .36);
        b.x -= (dx / d) * pull; b.y -= (dy / d) * pull;
        b.vx += (dx / d) * 190 - (dy / d) * 45;
        b.vy += (dy / d) * 190 + (dx / d) * 45;
      }
    }
    ready = true;
  };

  /* Screen-space coordinate of a body with 2.5D camera parallax */
  const screenOf = b => {
    const p = (b.z - .55) * 1.15;
    return [b.x + camX * p, b.y + camY * p];
  };

  const spawnSpark = (x, y, nx, ny, power) => {
    /* untested: more sparks at once than a hand makes */ if (sparks.length > 18) sparks.shift();
    const rays = [];
    for (let k = 0; k < 6; k++) {
      const ang = Math.atan2(ny, nx) + (k / 6) * TAU + (k % 2 ? .2 : -.2);
      const spd = (45 + (k % 3) * 28) * power;
      rays.push({ dx: Math.cos(ang) * spd, dy: Math.sin(ang) * spd, len: 5 + (k % 2) * 4 });
    }
    sparks.push({ x, y, u: 0, r: 10 + 18 * power, rays });
  };

  const spawnShockwave = (x, y) => {
    ripples.push({ x, y, u: 0, max: 280, w: 2, delay: 0 });
    ripples.push({ x, y, u: 0, max: 210, w: 1.2, delay: .09 });
    /* Ripple the background dust field radially */
    for (const m of dust) {
      const dx = m.x - x, dy = m.y - y, d = Math.hypot(dx, dy);
      if (d > 1 && d < 320) {
        const f = (1 - d / 320) * 160;
        m.vx += (dx / d) * f; m.vy += (dy / d) * f;
      }
    }
  };

  function separate(initial, dt) {
    const mobile = W < 760, topLim = mobile ? 68 : 80;
    for (let a = 0; a < bodies.length; a++) {
      const A = bodies[a], Ar = visR(A), isDragged = drag?.b === A;
      /* Smooth elliptical sanctuary tightly hugging the central title & buttons (never teleports) */
      if (!isDragged) {
        const dx = A.x - zone.cx, dy = A.y - zone.cy;
        if (mobile) {
          const limY = zone.hh + Ar + 6;
          if (Math.abs(dy) < limY) {
            const sy = dy >= 0 ? 1 : -1, pen = limY - Math.abs(dy);
            if (initial) { A.y = zone.cy + sy * (limY + 4); }
            else if (pen > Ar * .7) {
              A.vy += sy * 540 * dt;
              A.y += sy * Math.min(pen * .1, 4);
            } else {
              A.y += sy * Math.min(pen * .34, 9);
              const vn = A.vy * sy;
              if (vn < 0) A.vy -= 1.55 * vn * sy;
            }
          }
        } else {
          const ex = zone.rx + Ar + 6, ey = zone.ry + Ar + 6;
          const u = Math.hypot(dx / ex, dy / ey);
          if (u < 1) {
            let nx, ny;
            if (u < .001) { nx = 0; ny = -1; }
            else {
              const gx = dx / (ex * ex), gy = dy / (ey * ey), gl = Math.hypot(gx, gy) || 1;
              nx = gx / gl; ny = gy / gl;
            }
            if (initial) {
              const k = 1.03 / Math.max(u, .05);
              A.x = zone.cx + dx * k; A.y = zone.cy + dy * k;
            } else if (u < .78) {
              /* Released deep inside the title: glide smoothly outward instead of teleporting */
              A.vx += nx * 560 * dt; A.vy += ny * 560 * dt;
              A.x += nx * Math.min((1 - u) * 14, 4.5);
              A.y += ny * Math.min((1 - u) * 14, 4.5);
            } else {
              const pen = (1 - u) * Math.min(ex, ey);
              A.x += nx * Math.min(pen * .34, 9);
              A.y += ny * Math.min(pen * .34, 9);
              const vn = A.vx * nx + A.vy * ny;
              if (vn < 0) {
                if (vn < -42 && arcs.length < 10) {
                  arcs.push({ x: A.x - nx * Ar, y: A.y - ny * Ar, ang: Math.atan2(ny, nx), u: 0 });
                }
                A.vx -= 1.58 * vn * nx; A.vy -= 1.58 * vn * ny;
              }
            }
          }
        }
      }

      /* No line of words is covered: a figure goes round the box of each, as it is seen */
      if (!isDragged) {
        const [sx, sy] = screenOf(A);
        for (const w of words) {
          const dx = sx - lim(sx, w.l, w.r), dy = sy - lim(sy, w.t, w.b), d = Math.hypot(dx, dy), pen = Ar + 10 - d;
          if (pen <= 0 || d < .001) continue;
          const nx = dx / d, ny = dy / d, push = initial ? pen : Math.min(pen * .5, 9), vn = A.vx * nx + A.vy * ny;
          A.x += nx * push; A.y += ny * push;
          if (vn < 0) { A.vx -= 1.58 * vn * nx; A.vy -= 1.58 * vn * ny; }
        }
      }

      /* Viewport boundary cushion */
      if (!isDragged) {
        if (A.x < Ar + 10) { A.x = Ar + 10; if (A.vx < 0) A.vx = Math.abs(A.vx) * .84; }
        else if (A.x > W - Ar - 10) { A.x = W - Ar - 10; if (A.vx > 0) A.vx = -Math.abs(A.vx) * .84; }
        if (A.y < topLim + Ar + 8) { A.y = topLim + Ar + 8; if (A.vy < 0) A.vy = Math.abs(A.vy) * .84; }
        else if (A.y > H - Ar - 10) { A.y = H - Ar - 10; if (A.vy > 0) A.vy = -Math.abs(A.vy) * .84; }
      }

      /* Elastic circle-circle collisions matching each sculpture's exact circular bounds */
      for (let b = a + 1; b < bodies.length; b++) {
        const B = bodies[b], ex = B.x - A.x, ey = B.y - A.y, d = Math.hypot(ex, ey), minD = Ar + visR(B) + 5;
        if (d >= minD || d < .001) continue;
        const nx = ex / d, ny = ey / d, overlap = (minD - d) * .5;
        if (drag?.b !== A) { A.x -= nx * overlap; A.y -= ny * overlap; }
        if (drag?.b !== B) { B.x += nx * overlap; B.y += ny * overlap; }
        if (initial) continue;
        const rvx = B.vx - A.vx, rvy = B.vy - A.vy, vn = rvx * nx + rvy * ny;
        if (vn < 0) {
          const imp = -vn * .9;
          if (drag?.b !== A) { A.vx -= imp * nx; A.vy -= imp * ny; A.av += lim((rvx * ny - rvy * nx) * .0015, -1, 1) * .12; }
          if (drag?.b !== B) { B.vx += imp * nx; B.vy += imp * ny; B.av -= lim((rvx * ny - rvy * nx) * .0015, -1, 1) * .12; }
          if (-vn > 34) {
            const pA = screenOf(A), pB = screenOf(B);
            spawnSpark((pA[0] + pB[0]) / 2, (pA[1] + pB[1]) / 2, nx, ny, lim(-vn / 180, .45, 1.3));
          }
        }
      }
    }
  }

  /* Sanctuary-aware preview card: never overlaps the central headline or buttons */
  const hideTip = () => {
    cancelAnimationFrame(tipRaf);
    if (hot === -1 && !tip.classList.contains('open')) return;
    hot = -1; canvas.style.cursor = ''; tip.classList.remove('open', 'live', 'below', 'side', 'left');
    root.style.removeProperty('--hover-t');
  };

  const overlapsCore = (x, y, w, h) => x < zone.r && x + w > zone.l && y < zone.b && y + h > zone.t;

  const showTip = b => {
    const wasOpen = tip.classList.contains('open'), d = b.d;
    if (b.i !== lastTip) {
      lastTip = b.i;
      tip.style.setProperty('--t', `var(--${d.t})`);
      tipMark.className = 'mark ' + d.k;
      tipSub.textContent = [d.l, d.y, d.f].filter(Boolean).join(' · ');
      tipQ.textContent = d.q;
    }
    root.style.setProperty('--hover-t', `var(--${d.t})`);

    const [sx, sy] = screenOf(b);
    const tw = tip.offsetWidth, th = tip.offsetHeight, rad = visR(b) * b.sc + 14;
    const topLim = W < 760 ? 64 : 84, pad = 12;

    const cands = [
      { mode: 'above', x: lim(Math.round(sx - tw / 2), pad, W - tw - pad), y: Math.round(sy - rad - th) },
      { mode: 'below', x: lim(Math.round(sx - tw / 2), pad, W - tw - pad), y: Math.round(sy + rad) },
      { mode: 'right', x: Math.round(sx + rad), y: lim(Math.round(sy - th / 2), topLim, H - th - pad) },
      { mode: 'left',  x: Math.round(sx - rad - tw), y: lim(Math.round(sy - th / 2), topLim, H - th - pad) }
    ];
    /* Prefer outward side away from center so card opens cleanly into breathing room */
    if (sx < zone.cx - 80) [cands[2], cands[3]] = [cands[3], cands[2]];
    if (sy > zone.cy + 60) [cands[0], cands[1]] = [cands[1], cands[0]];

    const fits = c => c.x >= pad && c.x + tw <= W - pad && c.y >= topLim && c.y + th <= H - pad;
    let pick = cands.find(c => fits(c) && !overlapsCore(c.x, c.y, tw, th))
            /* untested: little room, or none, on every side of a figure that is passing */ || cands.find(c => fits(c))
            || cands[0];
    const bx = lim(pick.x, pad, W - tw - pad), by = lim(pick.y, topLim, H - th - pad);
    const isSide = pick.mode === 'left' || pick.mode === 'right';
    tip.classList.toggle('below', pick.mode === 'below');
    tip.classList.toggle('side', isSide);
    tip.classList.toggle('left', pick.mode === 'left');
    if (isSide) tip.style.setProperty('--ay', lim(Math.round(sy - by), 14, th - 14) + 'px');
    else tip.style.setProperty('--ax', lim(Math.round(sx - bx), 14, tw - 14) + 'px');
    tip.style.transform = `translate(${bx}px, ${by}px)`;

    if (!wasOpen) {
      tip.offsetWidth;
      tip.classList.add('open');
      cancelAnimationFrame(tipRaf);
      tipRaf = requestAnimationFrame(() => { if (tip.classList.contains('open')) tip.classList.add('live'); });
    }
  };

  /* Draw curved orbital link between two points, gently arcing outward from center */
  const linkControl = (x1, y1, x2, y2) => {
    const mx = (x1 + x2) / 2, my = (y1 + y2) / 2;
    const ox = mx - zone.cx, oy = my - zone.cy, ol = Math.hypot(ox, oy) || 1;
    const bulge = Math.min(48, Math.hypot(x2 - x1, y2 - y1) * .14);
    return [mx + (ox / ol) * bulge, my + (oy / ol) * bulge];
  };
  const quadAt = (x1, y1, cx, cy, x2, y2, u) => {
    const m = 1 - u;
    return [m * m * x1 + 2 * m * u * cx + u * u * x2, m * m * y1 + 2 * m * u * cy + u * u * y2];
  };

  /* Main animation & physics loop */
  const stage = new Flat(canvas, (g, w, h, t, dt) => {
    if (!ready || Math.abs(w - W) > 2 || Math.abs(h - H) > 2) { W = w; H = h; placeBodies(); }
    const P = Flat.P, still = calm.matches;
    elapsed += dt;

    /* 1. Spring-damped 2.5D camera parallax */
    const targetCamX = pointer && !still ? ((pointer.x / W) - .5) * -28 : 0;
    const targetCamY = pointer && !still ? ((pointer.y / H) - .5) * -20 : 0;
    camVX += ((targetCamX - camX) * 48 - camVX * 10) * dt;
    camVY += ((targetCamY - camY) * 48 - camVY * 10) * dt;
    camX += camVX * dt; camY += camVY * dt;

    /* 2. Ambient spontaneous harmonic pulse when idle */
    if (!still && hot === -1 && !drag && !hold) {
      if (elapsed > nextPulse && bodies.length) {
        const from = bodies[Math.floor((elapsed * 3.7) % bodies.length)];
        pulseIdx = from.i;
        pulseT = 0;
        nextPulse = elapsed + 5.2;
        const [px, py] = screenOf(from);
        ripples.push({ x: px, y: py, u: 0, max: from.r * 2.6, w: 1.2, delay: 0 });
      }
      if (pulseIdx >= 0) {
        pulseT += dt / 1.5;
        if (pulseT >= 1) pulseIdx = -1;
      }
    } else if (hot >= 0 || hold) {
      pulseIdx = -1;
    }

    /* 3. Gravity vortex state when holding on empty space */
    if (hold) hold.t += dt;
    const vortexOn = !still && hold && hold.t > .15;

    /* 4. Step bodies physics & trails */
    const hotBody = hot >= 0 ? bodies.find(x => x.i === hot) : null;
    for (const b of bodies) {
      b.alpha = still ? 1 : clamp((elapsed - b.birth) / .52);
      const isHot = b.i === hot || drag?.b === b;
      const sameHot = hotBody && b.d.t === hotBody.d.t;
      const targetSc = drag?.b === b ? 1.18 : isHot ? 1.26 : 1;
      const targetVis = hotBody && !drag ? (isHot ? 1 : sameHot ? .96 : .48) : 1;
      const targetRet = isHot ? 1 : 0;

      if (still) { b.sc = targetSc; b.scV = 0; b.vis = targetVis; b.ret = targetRet; }
      else {
        b.scV += ((targetSc - b.sc) * 340 - b.scV * 21) * dt;
        b.sc += b.scV * dt;
        b.vis += (targetVis - b.vis) * Math.min(1, dt * 10);
        b.ret += (targetRet - b.ret) * Math.min(1, dt * 14);
      }

      if (still) continue;
      if (drag && drag.b === b) {
        const p = (b.z - .55) * 1.15;
        const nx = drag.x - drag.ox - camX * p, ny = drag.y - drag.oy - camY * p;
        b.vx = b.vx * .5 + ((nx - b.x) / Math.max(dt, .008)) * .5;
        b.vy = b.vy * .5 + ((ny - b.y) / Math.max(dt, .008)) * .5;
        b.x = nx; b.y = ny;
        b.a += (0 - b.a) * Math.min(1, dt * 10); b.av *= .82;
      } else {
        const drift = isHot ? .08 : 1;
        b.vx += Math.cos(elapsed * .42 + b.phase) * 11 * dt * drift;
        b.vy += Math.sin(elapsed * .36 + b.phase * 1.3) * 11 * dt * drift;

        if (vortexOn) {
          /* Swirl nearby objects into a live orbital vortex around the held pointer */
          const dx = hold.x - b.x, dy = hold.y - b.y, dist = Math.hypot(dx, dy) || 1;
          if (dist < 480) {
            const pull = (1 - dist / 480) * 680 * dt;
            const tang = (1 - dist / 480) * 520 * dt;
            b.vx += (dx / dist) * pull - (dy / dist) * tang;
            b.vy += (dy / dist) * pull + (dx / dist) * tang;
            b.av += 1.4 * dt;
          }
        } else if (pointer && !isHot) {
          /* Silky hydrodynamic cursor wake */
          const [sx, sy] = screenOf(b);
          const dx = sx - pointer.x, dy = sy - pointer.y, dist = Math.hypot(dx, dy);
          if (dist > 1 && dist < b.r * 2.5) {
            const f = (1 - dist / (b.r * 2.5)) * 210 * dt;
            b.vx += (dx / dist) * f; b.vy += (dy / dist) * f;
          }
        }

        const damp = isHot ? Math.exp(-dt * 9) : Math.exp(-dt * .48);
        b.vx *= damp; b.vy *= damp;
        const maxSp = vortexOn ? 420 : 340, sp = Math.hypot(b.vx, b.vy);
        if (!isHot && sp > maxSp) { b.vx *= maxSp / sp; b.vy *= maxSp / sp; }
        b.x += b.vx * dt; b.y += b.vy * dt;

        if (isHot) { b.a += (0 - b.a) * Math.min(1, dt * 9); b.av *= Math.exp(-dt * 10); }
        else { b.a += b.av * dt; b.av *= Math.exp(-dt * .35); if (Math.abs(b.av) < .035) b.av += Math.sin(elapsed * .5 + b.phase) * .025 * dt; }
      }

      /* Record smooth trail history */
      const spNow = Math.hypot(b.vx, b.vy);
      const [sx, sy] = screenOf(b);
      b.trail.push([sx, sy, spNow]);
      if (b.trail.length > 16) b.trail.shift();
    }

    if (!still) separate(false, dt);
    if (hot >= 0 && !drag) { const b = bodies.find(x => x.i === hot); if (b) showTip(b); }

    /* 5. Architectural Mathematical Orrery Backdrop (deep parallax, razor crisp) */
    const ocx = zone.cx + camX * .28, ocy = zone.cy + camY * .28;
    const minDim = Math.min(W, H);
    const rings = [
      { r: Math.max(zone.hw * .9, minDim * .28), spd: .018, segs: 4, ticks: 24, a: .075 },
      { r: Math.max(zone.hw * 1.24, minDim * .42), spd: -.013, segs: 6, ticks: 48, a: .06 },
      { r: Math.max(zone.hw * 1.62, minDim * .58), spd: .009, segs: 8, ticks: 72, a: .045 }
    ];
    g.save();
    g.strokeStyle = P.ink; g.fillStyle = P.ink;
    /* Subtle crosshair hairlines through sanctuary center */
    g.globalAlpha = .04; g.lineWidth = 1;
    g.beginPath();
    g.moveTo(ocx - rings[2].r, ocy); g.lineTo(ocx + rings[2].r, ocy);
    g.moveTo(ocx, ocy - rings[2].r); g.lineTo(ocx, ocy + rings[2].r);
    g.stroke();

    for (const rg of rings) {
      const rot = still ? 0 : elapsed * rg.spd;
      g.globalAlpha = rg.a; g.lineWidth = 1;
      const step = TAU / rg.segs, gap = .12;
      for (let k = 0; k < rg.segs; k++) {
        g.beginPath();
        g.arc(ocx, ocy, rg.r, rot + k * step + gap, rot + (k + 1) * step - gap);
        g.stroke();
      }
      g.beginPath();
      for (let k = 0; k < rg.ticks; k++) {
        const a = rot + (k / rg.ticks) * TAU;
        const major = k % 6 === 0, len = major ? 7 : 3;
        const c = Math.cos(a), s = Math.sin(a);
        g.moveTo(ocx + c * (rg.r - len / 2), ocy + s * (rg.r - len / 2));
        g.lineTo(ocx + c * (rg.r + len / 2), ocy + s * (rg.r + len / 2));
      }
      g.stroke();
    }

    /* Deep-space reactive geometric dust motes */
    for (const m of dust) {
      if (!still) {
        if (vortexOn) {
          const dx = hold.x - (m.x + m.ox), dy = hold.y - (m.y + m.oy), d = Math.hypot(dx, dy) || 1;
          if (d < 340) { m.vx += (dx / d) * 140 * dt - (dy / d) * 110 * dt; m.vy += (dy / d) * 140 * dt + (dx / d) * 110 * dt; }
        }
        m.vx += -m.ox * 6 * dt; m.vy += -m.oy * 6 * dt;
        const md = Math.exp(-dt * 3.5);
        m.vx *= md; m.vy *= md;
        m.ox += m.vx * dt; m.oy += m.vy * dt;
      }
      const mx = m.x + m.ox + camX * m.z + (still ? 0 : Math.cos(elapsed * .25 + m.phase) * 4);
      const my = m.y + m.oy + camY * m.z + (still ? 0 : Math.sin(elapsed * .22 + m.phase) * 4);
      const excited = Math.min(1, Math.hypot(m.ox, m.oy) / 24);
      g.globalAlpha = (.09 + .16 * excited) * (0.6 + 0.4 * Math.sin(elapsed * .9 + m.phase));
      g.beginPath(); g.arc(mx, my, m.r + excited * .9, 0, TAU); g.fill();
    }
    g.restore();

    /* 6. Curved Harmonic Constellation Threads + Traveling Signal Pulses */
    const maxLink = Math.min(W, H) * .42;
    g.save();
    g.strokeStyle = P.ink; g.fillStyle = P.ink;
    for (let a = 0; a < bodies.length; a++) {
      const A = bodies[a]; if (A.alpha < .05) continue;
      const pA = screenOf(A);
      for (let b = a + 1; b < bodies.length; b++) {
        const B = bodies[b]; if (B.alpha < .05) continue;
        const sameField = A.d.t === B.d.t;
        const pB = screenOf(B);
        const dist = Math.hypot(pB[0] - pA[0], pB[1] - pA[1]);
        const lim = sameField ? maxLink * 1.45 : maxLink * .7;
        if (dist > lim) continue;
        const litHot = A.i === hot || B.i === hot;
        const litPulse = pulseIdx >= 0 && (A.i === pulseIdx || B.i === pulseIdx) && sameField;
        if (!sameField && !litHot) continue;
        const k = (1 - dist / lim) * Math.min(A.alpha, B.alpha);
        const [cx, cy] = linkControl(pA[0], pA[1], pB[0], pB[1]);

        g.globalAlpha = litHot && sameField ? .48 * k : litPulse ? .36 * k * Math.sin(pulseT * Math.PI) : litHot ? .18 * k : .12 * k;
        g.lineWidth = litHot && sameField ? 1.6 : 1;
        g.beginPath(); g.moveTo(pA[0], pA[1]); g.quadraticCurveTo(cx, cy, pB[0], pB[1]); g.stroke();

        /* Traveling signal beads along hovered or pulsing same-field threads */
        if (!still && ((litHot && sameField) || litPulse)) {
          const fromA = (litHot && A.i === hot) || (litPulse && A.i === pulseIdx);
          const u = litPulse ? pulseT : (elapsed * .75 + (a + b) * .17) % 1;
          const pos = fromA ? quadAt(pA[0], pA[1], cx, cy, pB[0], pB[1], u) : quadAt(pB[0], pB[1], cx, cy, pA[0], pA[1], u);
          g.globalAlpha = (litHot ? .78 : .55 * Math.sin(pulseT * Math.PI)) * k;
          g.beginPath(); g.arc(pos[0], pos[1], litHot ? 2.6 : 2, 0, TAU); g.fill();
        }
      }
    }
    g.restore();

    /* 7. Silky Velocity-Reactive Comet Trails */
    if (!still) {
      g.save();
      g.lineCap = 'round';
      for (const b of bodies) {
        if (b.trail.length < 3 || b.alpha < .2) continue;
        const sp = Math.hypot(b.vx, b.vy);
        const strength = clamp((sp - 24) / 220);
        if (strength < .03) continue;
        const col = P[b.d.k === 'refuted' ? 'red' : b.d.k === 'partial' ? 'sun' : 'leaf'];
        g.strokeStyle = col;
        for (let k = 1; k < b.trail.length; k++) {
          const f = k / b.trail.length;
          const p0 = b.trail[k - 1], p1 = b.trail[k];
          g.globalAlpha = f * f * strength * .34 * b.alpha * b.vis;
          g.lineWidth = 1.2 + f * 3.8 * strength;
          g.beginPath(); g.moveTo(p0[0], p0[1]); g.lineTo(p1[0], p1[1]); g.stroke();
        }
      }
      g.restore();
    }

    /* 8. Sanctuary Bounce Arcs, Collision Sparks, Shockwaves & Active Gravity Vortex */
    g.save();
    g.strokeStyle = P.ink; g.fillStyle = P.ink;

    /* Sanctuary force-field arcs */
    for (let i = arcs.length - 1; i >= 0; i--) {
      const ar = arcs[i]; ar.u += dt / .42;
      if (ar.u >= 1) { arcs.splice(i, 1); continue; }
      const ease = 1 - (1 - ar.u) ** 3;
      g.globalAlpha = (1 - ar.u) * .35; g.lineWidth = 1.8;
      g.beginPath(); g.arc(ar.x, ar.y, 14 + ease * 28, ar.ang - .85, ar.ang + .85); g.stroke();
    }

    /* Collision impact sparks */
    for (let i = sparks.length - 1; i >= 0; i--) {
      const sp = sparks[i]; sp.u += dt / .44;
      if (sp.u >= 1) { sparks.splice(i, 1); continue; }
      const ease = 1 - (1 - sp.u) ** 3, fade = 1 - sp.u;
      g.globalAlpha = fade * .48; g.lineWidth = 1.4;
      g.beginPath(); g.arc(sp.x, sp.y, 4 + ease * sp.r, 0, TAU); g.stroke();
      for (const r of sp.rays) {
        const px = sp.x + r.dx * ease * .45, py = sp.y + r.dy * ease * .45;
        const len = r.len * fade;
        const d = Math.hypot(r.dx, r.dy) || 1;
        g.beginPath(); g.moveTo(px, py); g.lineTo(px + (r.dx / d) * len, py + (r.dy / d) * len); g.stroke();
      }
    }

    /* Dual-ring harmonic shockwaves */
    for (let i = ripples.length - 1; i >= 0; i--) {
      const rp = ripples[i];
      if (rp.delay > 0) { rp.delay -= dt; continue; }
      rp.u += dt / .72;
      if (rp.u >= 1) { ripples.splice(i, 1); continue; }
      const ease = 1 - (1 - rp.u) ** 3;
      g.globalAlpha = (1 - rp.u) * .36; g.lineWidth = rp.w;
      g.beginPath(); g.arc(rp.x, rp.y, 10 + ease * rp.max, 0, TAU); g.stroke();
    }

    /* Live Gravity Vortex visual rings while holding empty space */
    if (vortexOn) {
      const grow = clamp((hold.t - .15) / .28), rot = elapsed * 2.2;
      g.lineWidth = 1.6;
      g.globalAlpha = .42 * grow;
      for (let k = 0; k < 3; k++) {
        g.beginPath(); g.arc(hold.x, hold.y, 26 * grow + 6, rot + k * (TAU / 3), rot + k * (TAU / 3) + 1.25); g.stroke();
      }
      g.globalAlpha = .24 * grow; g.lineWidth = 1.2;
      for (let k = 0; k < 4; k++) {
        g.beginPath(); g.arc(hold.x, hold.y, 58 * grow + 8, -rot * .7 + k * (TAU / 4), -rot * .7 + k * (TAU / 4) + .9); g.stroke();
      }
      g.globalAlpha = .65 * grow;
      g.beginPath(); g.arc(hold.x, hold.y, 3.5, 0, TAU); g.fill();
    }

    /* Elastic launch tether when dragging a sculpture */
    if (drag && drag.far > 8) {
      const [bx, by] = screenOf(drag.b);
      g.globalAlpha = .42; g.lineWidth = 1.5; g.setLineDash([4, 6]);
      g.beginPath(); g.moveTo(drag.sx, drag.sy); g.lineTo(bx, by); g.stroke();
      g.setLineDash([]);
      g.beginPath(); g.arc(drag.sx, drag.sy, 4, 0, TAU); g.stroke();
    }
    g.restore();

    /* 9. Paint cohesive 3D mathematical sculptures sorted back-to-front by depth z (hovered/dragged on top) */
    const drawOrder = bodies.slice().sort((a, b) => {
      const pa = (a.i === hot || drag?.b === a) ? 10 : a.z;
      const pb = (b.i === hot || drag?.b === b) ? 10 : b.z;
      return pa - pb;
    });

    for (const b of drawOrder) {
      const entry = imgs[b.i], eAlpha = b.alpha;
      if (eAlpha < .01) continue;
      const isHot = b.i === hot || drag?.b === b;
      const [sx, sy] = screenOf(b);
      const depthAlpha = isHot ? 1 : (.72 + .28 * clamp((b.z - .68) / .52));
      const s = b.r * 2.18 * b.sc * (.84 + .16 * eAlpha);

      g.save();
      g.translate(sx, sy);

      /* Precision animated dual-arc reticle tightly wrapped to the sculpture's true circular bounds */
      if (b.ret > .02) {
        const rr = visR(b) * b.sc + 8, rRot = still ? 0 : elapsed * .85;
        g.strokeStyle = P.ink; g.lineWidth = 1.8;
        g.globalAlpha = .72 * b.ret;
        for (let k = 0; k < 2; k++) {
          g.beginPath(); g.arc(0, 0, rr, rRot + k * Math.PI + .35, rRot + (k + 1) * Math.PI - .35); g.stroke();
        }
        g.lineWidth = 1; g.globalAlpha = .34 * b.ret;
        for (let k = 0; k < 4; k++) {
          const a = -rRot * .6 + k * (TAU / 4);
          g.beginPath(); g.arc(0, 0, rr + 6, a + .18, a + TAU / 4 - .18); g.stroke();
        }
        /* Four cardinal precision ticks */
        g.globalAlpha = .68 * b.ret; g.lineWidth = 1.6;
        g.beginPath();
        for (let k = 0; k < 4; k++) {
          const a = k * (TAU / 4), c = Math.cos(a), sn = Math.sin(a);
          g.moveTo(c * (rr - 3), sn * (rr - 3)); g.lineTo(c * (rr + 6), sn * (rr + 6));
        }
        g.stroke();
      }

      g.globalAlpha = eAlpha * depthAlpha * b.vis;
      g.rotate(b.a);
      if (entry.ready) g.drawImage(entry.img, -s * (.5 + entry.cx), -s * .94 * (.5 + entry.cy), s, s * .94);
      else Flat.dot(g, [0, 0], b.r * .45, P[b.d.k === 'refuted' ? 'red' : b.d.k === 'partial' ? 'sun' : 'leaf']);
      g.restore();
    }

    return !still || ripples.length > 0 || sparks.length > 0 || arcs.length > 0 || bodies.some(b => Math.abs(b.scV) > .01 || b.alpha < 1 || b.ret > .01);
  }, () => { measureZone(); });

  /* Pointer & touch controls: click-open, drag-fling, click-shockwave, hold-vortex */
  const posOf = e => { const r = canvas.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; };
  const hitBody = p => {
    /* Hit-test front-to-back matching draw order */
    const sorted = bodies.slice().sort((a, b) => b.z - a.z);
    for (const b of sorted) {
      const [sx, sy] = screenOf(b);
      if (Math.hypot(p.x - sx, p.y - sy) <= visR(b) * b.sc) return b;
    }
    return null;
  };

  canvas.addEventListener('pointerdown', e => {
    if (e.button) return;
    const p = posOf(e), b = hitBody(p);
    if (!b) {
      hold = { x: p.x, y: p.y, t: 0, id: e.pointerId };
      canvas.setPointerCapture(e.pointerId);
      spawnShockwave(p.x, p.y);
      if (!calm.matches) for (const o of bodies) {
        const [sx, sy] = screenOf(o);
        const dx = sx - p.x, dy = sy - p.y, d = Math.hypot(dx, dy);
        if (d > 1 && d < 340) { const f = (1 - d / 340) * 260; o.vx += (dx / d) * f; o.vy += (dy / d) * f; }
      }
      stage.wake(); return;
    }
    const [sx, sy] = screenOf(b);
    drag = { b, x: p.x, y: p.y, ox: p.x - sx, oy: p.y - sy, sx: p.x, sy: p.y, far: 0, meta: e.metaKey || e.ctrlKey || e.shiftKey };
    hot = b.i;
    canvas.setPointerCapture(e.pointerId);
    canvas.style.cursor = 'grabbing';
    if (e.pointerType === 'mouse') e.preventDefault();
    stage.wake();
  });

  canvas.addEventListener('pointermove', e => {
    const p = posOf(e);
    if (hold) { hold.x = p.x; hold.y = p.y; pointer = p; stage.wake(); return; }
    if (drag) {
      drag.x = p.x; drag.y = p.y; pointer = p;
      drag.far = Math.max(drag.far, Math.hypot(p.x - drag.sx, p.y - drag.sy));
      if (drag.far > 6) tip.classList.remove('open', 'live');
      stage.wake(); return;
    }
    if (!Flat.moved() || e.pointerType !== 'mouse') return;
    pointer = p;
    const b = hitBody(p);
    if (!b) { if (hot !== -1) hideTip(); return; }
    if (hot !== b.i) { hot = b.i; canvas.style.cursor = 'pointer'; showTip(b); stage.wake(); }
  });

  const release = e => {
    if (hold) {
      const h = hold; hold = null;
      /* Slingshot release burst if the user spun up a gravity vortex */
      if (h.t > .2 && !calm.matches) {
        spawnShockwave(h.x, h.y);
        for (const o of bodies) {
          const [sx, sy] = screenOf(o);
          const dx = sx - h.x, dy = sy - h.y, d = Math.hypot(dx, dy) || /* untested: exactly in the middle */ 1;
          if (d < 440) {
            const f = (1 - d / 440) * 420;
            o.vx += (dx / d) * f; o.vy += (dy / d) * f;
          }
        }
      }
      stage.wake(); return;
    }
    if (!drag) return;
    const d = drag; drag = null;
    canvas.style.cursor = hot >= 0 ? 'pointer' : '';
    if (e.type !== 'pointercancel' && d.far < 6) {
      const url = 'p/' + d.b.d.s + '.html';
      if (d.meta) window.open(url, '_blank');
      else location.href = url;
    } else if (d.far >= 6) {
      d.b.av = lim(d.b.vx * .004, -2.2, 2.2);
    }
    stage.wake();
  };

  canvas.addEventListener('pointerup', release);
  canvas.addEventListener('pointercancel', release);
  canvas.addEventListener('pointerleave', () => { if (!hold && !drag) { pointer = null; hideTip(); } });
  canvas.addEventListener('auxclick', e => { if (e.button !== 1) return; const b = hitBody(posOf(e)); if (b) window.open('p/' + b.d.s + '.html', '_blank'); });
  window.__front = { get spots() { return bodies.map(b => [...screenOf(b), visR(b) * b.sc, b.d.s]); }, get hot() { return hot; }, get rings() { return ripples.length; } };
  new ResizeObserver(measureZone).observe(core);
  onTheme(() => { loadImages(); stage.wake(); });
  loadImages();
})();
