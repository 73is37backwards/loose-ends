"""python3 model.py folder: the gramophone with three horns, made from numbers. One unit is the radius of the record, z is up, the deck is at 0, the front looks to -y.
Angles are in turns, clockwise from the far side. The horns are not here: they grow in the shader (engine.js), and a still copy is made for the baking of the light."""
import sys, json
import numpy as np
from kit import *
WOOD, ENAMEL, BRASS, KNURL, STEEL, BLACK, IVORY, JEWEL, GLASS, CORE, DISC, EDGE, STEM, WALL, SILK, RED, PLATE, SCALE, REED, FELT, DARK, SCREEN, HORN, PANEL, TRAY, TAB = range(26)
A0, RAIL, READ, PIVOT = -3 / 14, 1.26, .885, .345; CELL = .25 / 7
M = Model(); add = M.add; out_ = lambda q, s=1: face(q, s * (q[0][:, :2] * q[1][:, :2]).sum()); dirn = lambda a: np.array([np.sin(a * TAU), np.cos(a * TAU)])
# ---- the drum: walnut, turned and reeded, with a window on the motor
add('static', lathe([(1.800, -.03), (1.800, .040, .012), (1.830, .062, .02), (1.895, .060, .035), (1.937, .010, .035), (1.920, -.048, .02), (1.875, -.066, .010), (1.875, -.080)], WOOD, 256, 5, grain=True))
add('static', lathe([(1.865, -.078), (1.891, -.084, .010), (1.891, -.106, .010), (1.865, -.112)], BRASS, 256, 4), lathe([(1.865, -.590), (1.891, -.596, .010), (1.891, -.618, .010), (1.865, -.624)], BRASS, 256, 4))
WIN = .275; k = 133; w0, w1 = .5 + WIN / TAU, 1.5 - WIN / TAU; ns = int((w1 - w0) * k) * 9
z = np.linspace(-.108, -.594, 7); a = np.linspace(w0, w1, ns + 1); f = (a - w0) / (w1 - w0) * int((w1 - w0) * k); reed = 1.830 + .030 * np.sqrt(np.maximum(1 - (2 * (f % 1) - 1) ** 2, 0)); reed[-1] = 1.830
P = np.stack([np.stack([reed * np.sin(a * TAU), reed * np.cos(a * TAU), np.full_like(a, q)], -1) for q in z]); add('static', out_(grid(P, REED, np.stack(np.broadcast_arrays(z[:, None], (a * TAU * 2)[None]), -1))))
def bend(s, z, r): t = s / 1.845; return np.stack([r * np.sin(t), -r * np.cos(t), z], -1)
zc = -.351; hole = outline(.86, .36, .18, 16); th = np.arctan2(hole[:, 1], hole[:, 0]); hw, hh = WIN * 1.845 + .004, .245; sc = np.minimum(hw / np.maximum(abs(np.cos(th)), 1e-6), hh / np.maximum(abs(np.sin(th)), 1e-6)); rect = np.stack([np.cos(th) * sc, np.sin(th) * sc], 1)
for c in ((hw, hh), (-hw, hh), (-hw, -hh), (hw, -hh)): rect[np.argmin(np.hypot(*(rect - c).T))] = c
q = lambda L: np.concatenate([L, L[:1]]); u = np.linspace(0, 1, 5)[:, None, None]; S = q(hole)[None] * (1 - u) + q(rect)[None] * u; add('static', out_(grid(bend(S[..., 0], S[..., 1] + zc, 1.849), WOOD, np.stack([S[..., 0] + 3, S[..., 1]], -1), wrap=True)))
S = q(hole)[None] * np.ones((6, 1, 1)); d = np.linspace(1.845, 1.44, 6)[:, None]; k_ = grid(bend(S[..., 0], S[..., 1] + zc, d * np.ones(S.shape[1])), DARK, wrap=True); add('static', face(k_, -(k_[1][:, [0, 2]] * (k_[0][:, [0, 2]] - [0, zc])).sum()))
sec = np.array([(-1, 0), (-.92, .5), (-.5, .85), (0, .95), (.5, .85), (.92, .5), (1, 0)]) * .026; E = np.roll(hole, -1, 0) - np.roll(hole, 1, 0); E /= np.linalg.norm(E, axis=1, keepdims=True); No = np.stack([E[:, 1], -E[:, 0]], 1)
S = np.array([q(hole + No * x) for x, _ in sec]); add('static', out_(grid(np.array([bend(s[:, 0], s[:, 1] + zc, 1.845 + y * 1.25) for s, (_, y) in zip(S, sec)]), BRASS, wrap=True)))
P = q(outline(.9, .40, .19, 16)); u = np.linspace(0, 1, 3)[:, None, None]; S = P[None] * u; k_ = grid(np.stack([S[..., 0], np.full(S.shape[:2], -1.45), S[..., 1] + zc], -1), PLATE, S * 1.0, wrap=True); add('static', face(k_, -k_[1][:, 1].sum()))
P = q(hole * 1.0); S = P[None] * np.linspace(0, 1, 7)[:, None, None]; add('glass', grid(bend(S[..., 0], S[..., 1] + zc, 1.849), GLASS, S, wrap=True))
for s in (-.475, .475):  # small screws either side of the window
    add('static', lathe([(0, .014), (.013, .012, .004), (.018, 0)], STEEL, 16), at=T(*bend(np.array(s), np.array(zc), 1.849)) @ R('z', s / 2) @ R('x', np.pi / 2))
add('static', lathe([(1.865, -.622), (1.905, -.640, .012), (1.905, -.660, .010), (1.995, -.730, .05), (2.023, -.768, .02), (2.023, -.800, .012), (1.945, -.806)], WOOD, 256, 5, grain=True), lathe([(1.945, -.804), (0, -.804)], DARK, 48))
# ---- the deck: enamel over cut metal, and the well where the platter turns
add('static', lathe([(1.802, 0), (1.116, 0)], ENAMEL, 128, uv=(1, 1)), lathe([(1.118, -.004), (1.118, .012, .006), (1.090, .012, .006), (1.086, -.10)], BRASS, 160, 3), lathe([(1.088, -.09), (0, -.09)], BLACK, 64), lathe([(1.804, .004), (1.790, .010, .004), (1.775, -.002)], BRASS, 200, 3))
for i in range(7):  # seven cups in the rim before the glass, one for each cell; and the posts of the ring
    p = dirn(.5 + (3 - i) * CELL); add('static', lathe([(.052, .046), (.054, .066, .006), (.044, .072, .004), (.036, .058, .006), (0, .046)], BRASS, 32), at=T(*(p * 1.863), 0))
    p = dirn(A0 + (i + .5) / 7) * RAIL; add('static', lathe([(.062, 0), (.062, .010, .004), (.040, .020, .008), (.022, .036, .012), (.030, .070, .020), (.034, .090, .014), (.018, .120, .012), (.026, .150, .008), (.030, .172)], BRASS, 28, 3), at=T(*p, 0))
add('static', lathe([(1.206, .176), (1.206, .206, .006), (1.314, .206, .006), (1.314, .176, .006), (1.300, .168, .004), (1.220, .168, .004), (1.206, .176)], SCALE, 288, 3, uv=(1, 1)))
# ---- on the deck: a slab of black glass in the front, with a thin brass edge, and three ivory dials with a lever each
def sector(a0, a1, r0, r1, rad, n=48, k=7):
    """a piece of a ring with round corners, seen from above, anticlockwise"""
    L = []; m = (r0 + r1) / 2
    for r, a, b, s in ((r1, a1, a0, 1), (r0, a0, a1, -1)):
        e = rad / (r * TAU) * np.sign(b - a)
        for t in np.linspace(a + e, b - e, n): L.append(dirn(t) * r)
        c = dirn(b - e) * (r - s * rad); u = dirn(b - e) * s; v = np.array([dirn(b)[1], -dirn(b)[0]]) * np.sign(b - a)
        for q in np.linspace(0, np.pi / 2, k)[1:-1]: L.append(c + rad * (u * np.cos(q) + v * np.sin(q)))
        r2 = r0 if s > 0 else r1; e2 = rad / (r2 * TAU) * np.sign(b - a); c = dirn(b - e2) * (r2 + s * rad)
        for q in np.linspace(0, np.pi / 2, k)[1:-1]: L.append(c + rad * (v * np.cos(q) - dirn(b - e2) * s * np.sin(q)))
    L = np.array(L); return L if (L[:, 0] * np.roll(L[:, 1], -1) - L[:, 1] * np.roll(L[:, 0], -1)).sum() > 0 else L[::-1]
def slab(loop, prof, mats, tilt=lambda r: 0 * r):
    """the loop raised, each stretch of the profile with its own stuff, and lifted more towards the middle"""
    for (p0, p1), m in zip(zip(prof[:-1], prof[1:]), mats): q = plate(loop, [p0, p1], m, cap=(False, False), k=0); lift_(q, tilt); add('static', q if (q[1][:, 2].sum() >= 0) else face(q, -1))
def lift_(q, tilt): q[0][:, 2] += tilt(np.hypot(q[0][:, 0], q[0][:, 1]))
G0, G1, GA, GZ = 1.385, 1.715, .1235, .034; SL = .10; tilt = lambda r: (G1 - r) * SL   # the glass: from and to which radius, half its arc, its height outside, its slope
def screen(m, h, r0, r1, mat, rad, u0=0):
    """a slab of black glass round the angle m, h to each side, in a thin brass edge. All of them lie on one cone, so they are one family"""
    loop = sector(m - h - .0016, m + h + .0016, r0 - .016, r1 + .016, rad)
    for prof in ([(0, 0), (0, GZ - .004)], [(0, GZ - .004), (.0035, GZ)], [(.0035, GZ), (.0125, GZ)], [(.0125, GZ), (.016, GZ - .006)]): q = plate(loop, prof, BRASS, cap=(False, False), k=0); lift_(q, tilt); add('static', q if q[1][:, 2].sum() > -1e-6 else face(q, -1))
    r_ = np.linspace(r0 - .004, r1 + .004, 9); a_ = np.linspace(m + h + .0005, m - h - .0005, 97); P = np.array([[(*(dirn(a) * r), GZ - .003 + tilt(r)) for a in a_] for r in r_[::-1]]); q = grid(P, mat, np.stack(np.broadcast_arrays((u0 + (m + h - a_) / (2 * h))[None], ((r_[::-1] - r0) / (r1 - r0))[:, None]), -1)); add('static', q if q[1][:, 2].mean() > 0 else face(q, -1))
screen(.5, GA, G0, G1, SCREEN, .046)
# the three controls: a line of light in the glass, and a brass button that rides on it
SLOT = 1.597; MIDS = (.66175, .72225, .308); HALF = (.0243, .0243, .0545)
for i, (m, h) in enumerate(zip(MIDS, HALF)): screen(m, h, 1.45, 1.65, PANEL, .046, 2 * i)
add('cap', lathe([(.036, .040), (.036, .050), (.0425, .053, .003), (.0440, .058, .003), (.0440, .078, .004), (.0385, .085, .004), (.0330, .0835)], KNURL, 72, 4, wave=lambda a, z, r: .0012 * np.cos(36 * a) * ((z > .056) & (z < .080) & (r > .042))), lathe([(.0335, .0832), (.028, .0885, .004), (0, .0900)], IVORY, 48, 4))
# ---- the tray of the keys. Closed, its lip is the lower brass band of the drum; it slides out from there (engine.js). On it, nine tabs of ivory, each hinged at its front edge: made at the far side, y goes out
TC, TA, T0, T1, TZ = .51, .134, 1.42, 1.891, -.600; loop = sector(TC - TA, TC + TA, T0, T1, .046, 64)
add('tray', plate(loop, [(.004, -.618), (0, -.614, .004), (0, -.600, .004), (.004, -.596), (.014, -.596), (.017, TZ)], BRASS, cap=(False, False), k=3))
for z_, m, s in ((TZ, TRAY, 1), (-.618, WOOD, -1)):
    i_ = .0145 if s > 0 else .002; r_ = np.linspace(T1 - i_, T0 + i_, 9); a_ = np.linspace(TC + TA - i_ / (1.6 * TAU), TC - TA + i_ / (1.6 * TAU), 97); q = grid(np.array([[(*(dirn(a) * r), z_) for a in a_] for r in r_]), m, np.stack(np.broadcast_arrays((a_ * 12)[None], r_[:, None]), -1)); add('tray', face(q, s * q[1][:, 2].mean()))
F0, F1, FA = 1.576, 1.838, .0122; add('tab', plate(sector(-FA, FA, F0, F1, .030, 9, 5) - [0, F1], [(.003, 0), (0, .003), (0, .013, .003), (.004, .017)], TAB, k=2))
# ---- the platter and the record
add('platter', lathe([(1.0, .020), (1.050, .026, .006), (1.062, .040, .004), (1.062, .082, .004), (1.050, .096, .008), (.99, .098)], KNURL, 210, 3, uv=(1, 1)), lathe([(1.02, .098), (.2, .098)], FELT, 96))
add('platter', lathe([(.985, .100), (.9985, .106, .005), (.9985, .120, .005), (.990, .1262, .003)], EDGE, 200, 3), lathe([(.991, .1262), (.300, .1262), (.036, .1262)], DISC, 200), lathe([(.037, .100), (.037, .142, .004), (.028, .150, .004), (.018, .168, .006), (.017, .205, .010), (0, .216)], STEEL, 32, 4))
# ---- what rides on the ring: saddle, rollers, clamp and turret. Made at the far side; y goes out
sad = outline(.190, .215, .035, 5); add('carriage', plate(sad, [(.006, .211), (0, .217, .003), (0, .240, .006), (.010, .247, .004)], BRASS), at=T(0, RAIL))
for y in (RAIL - .078, RAIL + .078):
    add('carriage', plate(outline(.120, .030, .010, 3), [(0, .150, .004), (0, .222)], BRASS), at=T(0, y))
    for x in (-.075, .075): add('carriage', lathe([(.0, .012), (.012, .012, .003), (.022, .008, .003), (.017, 0, .004), (.022, -.008, .003), (.012, -.012, .003), (0, -.012)], STEEL, 20, 2), at=T(x, y, .190) @ R('x', np.pi / 2))
for x, y in ((-.075, -.085), (.075, -.085), (-.075, .085), (.075, .085)): add('carriage', lathe([(0, .010), (.010, .009, .003), (.013, 0)], STEEL, 14, 2), at=T(x, RAIL + y, .247))
add('carriage', lathe([(.0, .062), (.026, .060, .006), (.030, .050, .003), (.030, .026, .003), (.024, .018, .004), (.010, .014), (.010, 0)], KNURL, 48, 3, wave=lambda a, z, r: .0014 * np.cos(24 * a) * ((z > .022) & (z < .054) & (r > .028))), at=T(0, RAIL + .105, .185) @ R('x', -np.pi / 2))
add('carriage', lathe([(.074, .245), (.074, .254, .004), (.056, .264, .010), (.044, .285, .012), (.050, .300, .006), (.058, .312, .006), (.056, .326, .004), (.044, .332)], BRASS, 40, 4), at=T(0, RAIL))
add('carriage', ball(.052, STEEL, 32, 16), at=T(0, RAIL, PIVOT))
# ---- the arm: a bent tube that ends in the round box where a needle becomes sound. It lifts about the ball
t = np.linspace(0, 1, 26)[:, None]; B = [np.array(p) for p in ((0, RAIL - .035, PIVOT), (0, RAIL - .16, PIVOT + .022), (0, READ + .21, PIVOT + .055), (0, READ + .085, .318))]; C = (1 - t) ** 3 * B[0] + 3 * t * (1 - t) ** 2 * B[1] + 3 * t * t * (1 - t) * B[2] + t ** 3 * B[3]; add('arm', sweep(C, .038 - .011 * t[:, 0], BRASS, 24, up=(1, 0, 0)))
add('arm', lathe([(.040, -.010), (.049, -.008, .003), (.049, .012, .004), (.040, .016)], BRASS, 28, 3), at=T(0, RAIL - .060, PIVOT + .004) @ R('x', np.pi / 2)); add('arm', lathe([(.024, -.006), (.031, -.005, .002), (.031, .008, .003), (.024, .010)], BRASS, 24, 3), at=T(0, READ + .120, .335) @ R('x', np.pi / 2 + .5))
box = T(0, READ, .286) @ R('y', np.pi / 2)
add('arm', lathe([(0, .026), (.080, .026), (.086, .031, .003), (.106, .031, .006), (.116, .020, .007), (.116, -.020, .007), (.106, -.031, .006), (.086, -.031, .003), (.080, -.026), (0, -.026)], BRASS, 72, 4), at=box)
for f in (0, np.pi): add('arm', lathe([(0, .034), (.012, .033, .003), (.080, .0275)], JEWEL, 48), at=box @ R('y', f))   # the colour that it sings, on both faces
for i in range(6): add('arm', lathe([(0, .036), (.006, .035, .002), (.008, .029)], STEEL, 12, 2), at=box @ R('y', i // 3 * np.pi) @ R('z', i / 3 * TAU + .5) @ T(.096, 0, 0))
add('arm', sweep([(.0, READ, .185), (0, READ, .150)], [.013, .010], STEEL, 12, up=(1, 0, 0)), sweep([(0, READ + .001, .152), (0, READ, .131)], [.0045, .0020], STEEL, 8, up=(1, 0, 0))); add('arm', lathe([(0, .010), (.012, .009, .002), (.014, 0, .002), (.010, -.004)], KNURL, 20, 2), at=T(0, READ, .156))
# ---- the crank, about its own axis: x across, y along the axle and out of the drum
add('crank', lathe([(.0, .245), (.040, .243, .006), (.046, .225, .008), (.046, .165, .006), (.034, .155, .004), (.028, .10), (.028, -.1)], BRASS, 32, 3), at=R('x', -np.pi / 2))
t = np.linspace(0, 1, 18)[:, None]; B = [np.array(p) for p in ((0, .195, 0), (.02, .20, .16), (-.03, .235, .24), (0, .25, .375))]; C = (1 - t) ** 3 * B[0] + 3 * t * (1 - t) ** 2 * B[1] + 3 * t * t * (1 - t) * B[2] + t ** 3 * B[3]; add('crank', sweep(C, .027 - .007 * t[:, 0], BRASS, 16, up=(0, 1, 0)))
add('crank', lathe([(0, .375), (.030, .370, .010), (.052, .330, .02), (.056, .270, .03), (.044, .160, .04), (.036, .085, .01), (.030, .080)], WOOD, 36, 5, grain=True), lathe([(.030, .082), (.042, .078, .004), (.042, .058, .004), (.030, .046, .004), (.030, .01), (.022, -.028, .008), (0, -.032)], BRASS, 32, 3), at=T(0, .25, .375) @ R('x', -np.pi / 2))
CR = .345; add('static', lathe([(.095, .03), (.095, .044, .004), (.072, .056, .008), (.050, .060, .004), (.044, .075, .004), (.030, .076)], BRASS, 48, 4), at=T(*(dirn(CR) * 1.830), -.300) @ turn(CR) @ R('x', -np.pi / 2) @ np.diag([1.25, 1.25, 1.25, 1]))
# ---- the motor behind the glass: a spring barrel, two wheels, and the governor with its three weights
fr = lambda x, z, y=-1.58: T(x, y, zc - .035 + z) @ R('x', np.pi / 2)
add('gear1', *gear(.150, 48, .014, .022, BRASS, spokes=6)); add('gear2', *gear(.036, 11, .014, .036, STEEL)); add('gear2', *gear(.098, 40, .011, .016, BRASS, spokes=5), at=T(0, 0, .034)); add('gear3', *gear(.024, 9, .012, .03, STEEL)); add('gear3', lathe([(0, .02), (.055, .018, .003), (.055, .010, .003), (.02, .008)], BRASS, 40, 3), at=T(0, 0, .02))
for x, zz in ((-.250, 0), (-.068, .026), (.052, .008)): add('static', lathe([(0, .10), (.012, .098, .004), (.016, .07), (.016, -.14)], STEEL, 16, 2), at=fr(x, zz)); add('static', lathe([(.034, -.118), (.030, -.108, .004), (.016, -.106)], IVORY, 20, 2), at=fr(x, zz))
g = lathe([(.008, -.20), (.008, .20)], STEEL, 12); add('gov', g, lathe([(.008, .135), (.050, .133, .003), (.052, .125, .003), (.008, .120)], BRASS, 40, 3), lathe([(.008, -.06), (.018, -.062, .003), (.018, -.085, .003), (.008, -.088)], BRASS, 20, 2), lathe([(.008, .116), (.018, .114, .003), (.018, .09, .003), (.008, .088)], BRASS, 20, 2))
for i in range(3):
    t = np.linspace(-1, 1, 15); C = np.stack([.018 + .046 * np.cos(t * np.pi / 2) ** .8, 0 * t, .015 + t * .088], 1); add('gov', sweep(C, np.full(15, .0042), STEEL, 6, up=(0, 1, 0)), at=R('z', i / 3 * TAU)); add('gov', ball(.021, BRASS, 18, 10), at=R('z', i / 3 * TAU) @ T(.066, 0, .015))
for x in (.075, .425): add('static', plate(outline(.016, .070, .006, 3), [(0, -.12), (0, .03, .003), (.002, .032)], BRASS), at=fr(x, -.062))
# ---- a bead
add('bead', ball(.043, JEWEL, 28, 14))
# ---- it stands on three needles of its own: walnut, a brass collar, and a steel point that touches the water
WATER = -2.30; TOP_, FOOT = (1.36, -.80), (1.70, WATER); tilt_ = np.arctan2(FOOT[0] - TOP_[0], TOP_[1] - FOOT[1]); LEN = np.hypot(FOOT[0] - TOP_[0], TOP_[1] - FOOT[1])
wood_ = lathe([(.030, -.02), (.080, -.024, .01), (.097, -.12, .06), (.084, -.42, .3), (.044, -.955, .02), (.030, -.965)], WOOD, 56, 8, grain=True); V_, N_, U_, F_, m_ = wood_; wood_ = (V_, N_, U_[:, ::-1] * [1, .25], F_, m_)
for a in (0, 1 / 3, 2 / 3):
    at = turn(a) @ T(0, TOP_[0], TOP_[1]) @ R('x', tilt_)
    add('stem', wood_, lathe([(.20, .004), (.20, -.012, .006), (.120, -.022, .006), (.108, -.050, .006), (.086, -.056)], BRASS, 64, 4), lathe([(.030, -.940), (.0465, -.943, .004), (.0465, -.960, .004), (.0425, -.966, .003), (.0425, -.985, .003), (.0450, -.990, .003), (.0450, -1.004, .003), (.030, -1.030, .02), (.020, -1.045)], BRASS, 48, 4), lathe([(.0225, -1.020), (.0215, -1.050, .01), (.0170, -1.32, .1), (.0045, -LEN + .02, .01), (.0012, -LEN)], STEM, 32, 5), at=at)
def horn(b=1., nt=70, na=98):
    """the same flower as in the shader, open by b"""
    t = np.linspace(0, 1, nt)[:, None]; a = np.linspace(0, TAU, na + 1)[None]; sm = lambda a, b, x: (lambda q: q * q * (3 - 2 * q))(np.clip((x - a) / (b - a), 0, 1)); mx = lambda x, y: x + (y - x) * b
    B = [np.array(p) for p in ((RAIL + .02, PIVOT), (1.60, .36), (mx(1.50, 1.44), mx(.80, .92)), (mx(1.74, 1.93), mx(1.16, 1.26)))]; C = (1 - t) ** 3 * B[0] + 3 * t * (1 - t) ** 2 * B[1] + 3 * t * t * (1 - t) * B[2] + t ** 3 * B[3]; D = 3 * (1 - t) ** 2 * (B[1] - B[0]) + 6 * t * (1 - t) * (B[2] - B[1]) + 3 * t * t * (B[3] - B[2]); D /= np.linalg.norm(D, axis=1, keepdims=True)
    lobe = abs(np.sin(3.5 * a)) ** .55; op = .030 + .055 * t ** 2 + .16 * t ** 6 + .27 * t ** 16; r = op * (1 - .13 * (1 - lobe) * sm(.55, 1, t)); ax = .07 * lobe * sm(.8, 1, t) - .10 * sm(.90, 1, t) ** 2
    y = C[:, :1] + D[:, :1] * ax - D[:, 1:] * r * np.cos(a); z_ = C[:, 1:] + D[:, 1:] * ax + D[:, :1] * r * np.cos(a); return np.stack([r * np.sin(a), y, z_], -1)
if __name__ == '__main__':
    H = horn(); add('horn', grid(H, IVORY, wrap=True)); out = {}; info = {}; V0 = F0 = 0
    for name, L in M.parts.items():
        o = 0; Vs, Ns, Us, Fs, Ms = [], [], [], [], []
        for V, N, U, F, m in L: Vs.append(V); Ns.append(N); Us.append(U); Fs.append(F + o); Ms.append(np.full(len(V), m)); o += len(V)
        out[name + '_v'], out[name + '_n'], out[name + '_u'], out[name + '_f'], out[name + '_m'] = map(np.concatenate, (Vs, Ns, Us, Fs, Ms)); print(name, o, sum(len(f) for f in Fs))
    np.savez(sys.argv[1] + '/parts.npz', **out)
