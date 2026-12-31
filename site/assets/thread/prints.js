/* What is written on the machine: gold laid into the enamel of the deck, and the label of the record. Drawn once, on two sheets. */
window.Prints = (() => {
  const TAU = Math.PI * 2, FACE = 'Schibsted, system-ui, sans-serif';
  /* letters along a circle; up: their feet towards the middle */
  const round = (c, s, r, a, size, weight, track, up = false) => { c.font = `${weight} ${size}px ${FACE}`; c.textAlign = 'center'; c.textBaseline = 'alphabetic'; if (/[\u0590-\u0fff]/.test(s)) { /* letters that hold hands are not taken apart */ c.save(); c.rotate(a); c.fillText(s, 0, up ? -r : r); c.restore(); return; } const W = [...s].map(k => c.measureText(k).width + track), all = W.reduce((x, y) => x + y, 0) - track, d = up ? 1 : -1; let x = -all / 2;[...s].forEach((k, i) => { const w = W[i] - track, b = a + d * (x + w / 2) / r; c.save(); c.rotate(b); c.translate(0, up ? -r : r); c.fillText(k, 0, 0); c.restore(); x += W[i]; }); };
  return {
    deck(c, w, h) {
      const u = w / 3.64; c.translate(w / 2, h / 2); c.strokeStyle = c.fillStyle = '#fff'; const ring = (r, t, a = 0, b = TAU) => { c.lineWidth = t * u; c.beginPath(); c.arc(0, 0, r * u, a, b); c.stroke(); };
      ring(1.772, .010); ring(1.752, .0035); ring(1.158, .0045); ring(1.146, .0018);
      /* round the back, a band of loops: one thread that never ends */
      const g0 = -Math.PI / 2, side = .232 * TAU; c.lineWidth = .0040 * u; for (const f of [0, Math.PI]) { c.beginPath(); for (let i = 0; i <= 900; i++) { const t = i / 900, a = g0 - side + 2 * side * t, r = (1.655 + .030 * Math.sin(t * 49 * TAU / 2 + f)) * u, x = Math.cos(a) * r, y = Math.sin(a) * r; i ? c.lineTo(x, y) : c.moveTo(x, y); } c.stroke(); } ring(1.702, .0030, g0 - side, g0 + side); ring(1.608, .0030, g0 - side, g0 + side);
      /* the band ends in a small ring at each side */
      for (const q of [-1, 1]) { const a = g0 + q * (side + .013), x = Math.cos(a) * 1.655 * u, y = Math.sin(a) * 1.655 * u; c.lineWidth = .0042 * u; c.beginPath(); c.arc(x, y, .020 * u, 0, TAU); c.stroke(); c.beginPath(); c.arc(x, y, .006 * u, 0, TAU); c.fill(); }
    },
    label(c, w, words = 'Three needles, one disc', gaps = '1 : 2 : 4', side = 'Side one  ·  two colours') {
      const r = w / 2; c.translate(r, r); c.fillStyle = '#efe3cb'; c.fillRect(-r, -r, w, w); c.fillStyle = '#7d1c18'; c.beginPath(); c.arc(0, 0, r * 1.1, Math.PI, TAU); c.fill(); c.strokeStyle = '#d9a75a'; c.lineWidth = r * .012; for (const q of [.955, .30]) { c.beginPath(); c.arc(0, 0, r * q, 0, TAU); c.stroke(); } c.lineWidth = r * .006; c.beginPath(); c.arc(0, 0, r * .92, 0, TAU); c.moveTo(-r * .92, 0); c.lineTo(-r * .3, 0); c.moveTo(r * .3, 0); c.lineTo(r * .92, 0); c.stroke();
      c.fillStyle = '#f0e4cc'; round(c, 'Loose Ends', r * .70, 0, r * .19, 700, -r * .004, true); round(c, words, r * .52, 0, r * .078, 500, 0, true); c.fillStyle = '#4a1512'; round(c, gaps, r * .62, 0, r * .17 * Math.min(1, 14 / gaps.length), 700, 0); round(c, side, r * .80, 0, r * .070 * Math.min(1, 34 / side.length), 500, 0);
    }
  };
})();
