/* The sounds of the gramophone. Nothing is recorded: each one is made here, small, dry at the source and set in the same wooden room. */
window.Sounds = (() => {
  let a = null, out, low, room, dry, bend, singing = false, hum, hiss, brush, pen, noise, muted = false; const last = [0, 0, 0]; let swell = 0, volume = .5, colour = .5, power = 0;
  const now = () => a.currentTime, on = () => a && a.state === 'running' && volume > 0 && !muted;
  function start() {
    if (!a) {
      const A = window.AudioContext || window.webkitAudioContext; if (!A) return; a = new A({ latencyHint: 'interactive' }); const R = a.sampleRate; out = a.createGain(); low = a.createBiquadFilter(); low.type = 'lowpass'; low.Q.value = .2; const lim = a.createDynamicsCompressor(); lim.threshold.value = -14; lim.ratio.value = 4; lim.attack.value = .004; lim.release.value = .2; out.connect(low); low.connect(lim); lim.connect(a.destination);
      /* the room: a short warm tail that darkens as it goes */
      const n = Math.floor(R * 2.2), b = a.createBuffer(2, n, R); for (let c = 0; c < 2; c++) { const d = b.getChannelData(c); let l = 0; for (let i = 0; i < n; i++) { const t = i / n, k = .06 + .5 * (1 - t) ** 3; l += k * ((Math.random() * 2 - 1) - l); d[i] = l * (1 - t) ** 2.6 * Math.min(1, i / 300); } } room = a.createConvolver(); room.buffer = b; const wet = a.createGain(); wet.gain.value = .55; room.connect(wet); wet.connect(out); dry = a.createGain(); dry.connect(out); dry.connect(room);
      /* the pitch of everything that sings, in cents, also of what is still ringing */ bend = a.createConstantSource(); bend.offset.value = 0; bend.start();
      noise = a.createBuffer(1, R * 4, R); { const d = noise.getChannelData(0); let l = 0; for (let i = 0; i < d.length; i++) { l += .02 * ((Math.random() * 2 - 1) - l); d[i] = Math.random() * 2 - 1; } }
      /* the surface of a record: a breath, and a small tick now and then */
      const crack = a.createBuffer(1, R * 6, R); { const d = crack.getChannelData(0); for (let k = 0; k < 46; k++) { const p = Math.floor(Math.random() * (d.length - 400)), v = Math.random() ** 3 * .5 + .04, w = 12 + Math.random() * 60; for (let i = 0; i < 300; i++) d[p + i] += v * Math.exp(-i / w) * Math.sin(i * (.3 + Math.random() * .1)); } for (let i = 0; i < d.length; i++) d[i] += (Math.random() * 2 - 1) * .010; }
      const loop = (buf, type, f, q) => { const s = a.createBufferSource(), F = a.createBiquadFilter(), g = a.createGain(); s.buffer = buf; s.loop = true; F.type = type; F.frequency.value = f; F.Q.value = q; g.gain.value = 0; s.connect(F); F.connect(g); g.connect(dry); s.start(); return { g: g.gain, f: F.frequency }; };
      hiss = loop(crack, 'bandpass', 2300, .4); brush = loop(noise, 'bandpass', 900, .9); pen = loop(noise, 'bandpass', 4200, 2.2); { const o = a.createOscillator(), o2 = a.createOscillator(), g = a.createGain(); o.frequency.value = 55; o2.frequency.value = 110; const h = a.createGain(); h.gain.value = .25; o.connect(g); o2.connect(h); h.connect(g); g.gain.value = 0; g.connect(dry); o.start(); o2.start(); hum = { g: g.gain, a: o.frequency, b: o2.frequency }; }
      level();
    }
    if (a.state === 'suspended') a.resume();
  }
  function level() { if (!a) return; out.gain.setTargetAtTime(muted ? 0 : 1.7 * volume ** 1.6, now(), .03); low.frequency.setTargetAtTime(1600 * 2 ** (colour * 2), now(), .03); /* from an octave below to an octave above */ bend.offset.setTargetAtTime(2400 * (colour - .5), now(), .02); }
  /* a struck thing: a few pure tones, each with its own fall */
  function struck(f, parts, v, pan = 0, rise = .004, t = 0) { const at = now() + t, P = a.createStereoPanner ? a.createStereoPanner() : a.createGain(); if (P.pan) P.pan.value = pan; P.connect(dry); for (const [k, l, d] of parts) { const o = a.createOscillator(), g = a.createGain(); o.frequency.value = f * k; if (singing) bend.connect(o.detune); g.gain.value = 0; /* silent from birth: a busy browser may let a sound out before its envelope */ g.gain.setValueAtTime(0, at); g.gain.linearRampToValueAtTime(v * l, at + rise); g.gain.setTargetAtTime(0, at + rise, d / 3.5); o.connect(g); g.connect(P); o.start(at); o.stop(at + rise + d * 2.2); } }
  const sung = (...x) => { singing = true; struck(...x); singing = false; };
  function puff(f, q, v, d, type = 'bandpass', t = 0) { const s = a.createBufferSource(), F = a.createBiquadFilter(), g = a.createGain(), at = now() + t; s.buffer = noise; F.type = type; F.frequency.value = f; F.Q.value = q; g.gain.value = 0; g.gain.setValueAtTime(v, at); g.gain.setTargetAtTime(0, at, d / 3); s.connect(F); F.connect(g); g.connect(dry); s.start(at, Math.random() * 3); s.stop(at + d * 2.5); }
  const FELT = [[1, 1, 1.5], [2, .28, .8], [3.01, .07, .35], [5.4, .02, .08]], NOTES = [[293.66, 440], [349.23, 523.25], [220, 329.63]];
  return {
    start, level, get state() { return a && a.state; }, get ctx() { return a; }, get out() { return low; }, set volume(v) { volume = v; level(); }, get volume() { return volume; }, set tone(v) { colour = v; level(); }, get tone() { return colour; },
    /* a needle meets the other colour: a felted note, its own for each needle, the lower for blue and the higher for gold */
    note(j, c, pan) { if (!on()) return; const gap = now() - last[j]; if (gap < .11) return; last[j] = now(); sung(NOTES[j][c], FELT, .055 * (gap < .4 ? .55 : 1), pan * .6, .006); },
    /* what the pitch is now, while it is being chosen */
    sample() { if (!on()) return; sung(293.66, FELT, .055, -.3, .006); },
    /* the three agree: the notes of the three, opened out and let ring */
    agree(c) { if (!on()) return; if (now() - swell < 1.1) return; swell = now();[c ? 146.83 : 110, c ? 220 : 164.81, c ? 293.66 : 220, c ? 369.99 : 277.18, c ? 440 : 329.63].forEach((f, i) => sung(f, [[1, 1, 2.6], [2, .16, 1.4]], .034, (i - 2) * .22, .05, i * .035)); },
    lever(v) { if (!on()) return; puff(1900, 1.2, .10, .025); puff(420, 1, .15, .05, 'bandpass', .012); struck(v ? 118 : 96, [[1, 1, .16], [2.7, .3, .05]], .15, .4, .002, .01); },
    drop() { if (!on()) return; struck(82, [[1, 1, .18]], .14, 0, .003); puff(700, .7, .10, .07); puff(3200, .8, .035, .25, 'bandpass', .05); }, lift() { if (!on()) return; puff(1500, .8, .05, .06); },
    tick(k = 0) { if (!on()) return; struck(1240 + 40 * (k % 7), [[1, 1, .06], [2.4, .4, .03]], .035, 0, .001); struck(190, [[1, 1, .07]], .09, 0, .002); }, pin(i, c) { if (!on()) return; const s = [220, 246.94, 293.66, 329.63, 369.99, 440, 493.88][i]; sung(c ? s * 2 : s, [[1, 1, 1.1], [2.76, .22, .5], [5.4, .06, .2]], .05, Math.sin(i / 7 * 6.283) * .5, .002); }, rise(i) { if (!on()) return; const s = [220, 246.94, 293.66, 329.63, 369.99, 440, 493.88][i]; sung(s, [[1, 1, 1.4], [2, .2, .6]], .034, Math.sin(i / 7 * 6.283) * .5, .03); }, cap() { if (!on()) return; struck(300, [[1, 1, .05]], .05, .5, .002); },
    done() { if (!on()) return;[293.66, 369.99, 440, 587.33].forEach((f, i) => sung(f, FELT, .04, (i - 1.5) * .25, .01, i * .09)); },
    /* what goes on all the time: the motor, the groove, the brush */
    run(speed, down, painting) { if (!a) return; const t = now(), s = Math.min(1.4, Math.abs(speed) / .07); hum.g.setTargetAtTime(.010 * Math.min(1, s) * power, t, .15); hum.a.setTargetAtTime(20 + 35 * Math.min(1, s), t, .1); hum.b.setTargetAtTime(40 + 70 * Math.min(1, s), t, .1); hiss.g.setTargetAtTime(down / 3 * Math.min(1, s) * .16, t, .12); hiss.f.setTargetAtTime(900 + 1500 * Math.min(1, s), t, .2); brush.g.setTargetAtTime(painting * .075, t, .05); brush.f.setTargetAtTime(600 + 900 * painting, t, .08); }, set power(v) { power = v; }, get muted() { return muted; }, set muted(v) { muted = v; level(); },
    /* the crank: a pawl that falls between two teeth */
    ratchet(k) { if (!on()) return; puff(2500, 1.6, .055, .014); struck(410 + 26 * k, [[1, 1, .045], [2.6, .3, .02]], .05, .35, .001); },
    /* a horn that opens: three tones that swell and leave */
    bloom(i) { if (!on()) return; const f = [146.83, 185, 220][i];[[1, 0], [1.5, .10], [2, .20]].forEach(([k, d], j) => sung(f * k, [[1, 1, 2.2], [2, .10, 1.2]], .030 - .006 * j, (i - 1) * .4, .16, d)); puff(620, .6, .035, .5, 'bandpass', .02); },
    /* a string of light pulled tight between three pins; each stop has its own */
    string(i) { if (!on()) return; const f = [220, 246.94, 293.66, 329.63, 369.99, 440, 493.88][i];[1, 1.5, 2].forEach((k, j) => sung(f * k, [[1, 1, 1.5], [2, .32, .7], [3, .12, .35]], .030, (j - 1) * .35, .003, j * .055)); },
    /* a twin is one note twice, from both sides of the room: low in blue, high in gold. The first to come to a triangle is heard alone; seven of them make the scale, and any other falls on a note that has already been */
    twin(i, c, n) { if (!on()) return; const f = [220, 246.94, 293.66, 329.63, 369.99, 440, 493.88][i] * (c ? 1 : .5), P = [[1, 1, 1.2], [2, c ? .18 : .5, .7], [3, c ? .05 : .22, .4]]; [-.5, .5].forEach((p, j) => sung(f, P, .045, p, .004, j * .115)); if (n > 1) [-.3, .3].forEach((p, j) => sung(f * 1.5, P, .034, p, .004, j * .115)); },
    /* a key of the tray: wood on felt, a little higher from left to right, and a latch that holds it or lets it go. And the tray itself on its rails */
    tab(i, on_) { if (!on()) return; struck(150 + 9 * i, [[1, 1, .10], [2.7, .25, .04]], .13, (i - 4) * .1, .002); puff(on_ ? 2100 : 1500, 1.4, .06, .018, 'bandpass', on_ ? .035 : .01); },
    tray(open) { if (!on()) return; puff(520, .8, .055, .75, 'bandpass'); puff(1500, .7, .018, .6, 'bandpass', .05); struck(open ? 96 : 84, [[1, 1, .18], [2.4, .3, .06]], .13, 0, .003, open ? .85 : .75); },
    fly(i) { if (!on()) return; puff(900 + 160 * i, 1.4, .022, .22); }, night() { if (!on()) return;[73.42, 110, 164.81].forEach((f, j) => sung(f, [[1, 1, 4], [2, .12, 2.4]], .030 - .006 * j, (j - 1) * .3, .9, j * .12)); }, dawn() { if (!on()) return;[146.83, 220, 293.66, 369.99, 554.37].forEach((f, j) => sung(f, [[1, 1, 3.6], [2, .10, 2]], .026 - .003 * j, (j - 2) * .25, .6, j * .22)); },
    thread(v) { if (pen) { pen.g.setTargetAtTime(v * .012, now(), .06); pen.f.setTargetAtTime(3400 + 1600 * v, now(), .2); } }
  };
})();
