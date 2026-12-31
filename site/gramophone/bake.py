"""blender -b --factory-startup -P bake.py -- folder: the soft light of the evening, the night and the dawn at every point of the machine, and on the deck and the record.
What is baked is the light of the room and all that has bounced; the lamp or the sun itself is cast live, with moving shadows.
Then once more with -- folder tray: the tray of the keys, which is baked open and must not darken what is there when it is closed."""
import bpy, sys, os, time, math, numpy as np
sys.argv.insert(sys.argv.index('--') + 2, 'bake') if len(sys.argv) <= sys.argv.index('--') + 2 else None
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from scene import *
KEYS = [(.78, .50, .46), (.10, .24, 1), (-.80, .46, .56)]; KEYC = [(5.6, 3.25, 1.85), (3.1, 2.75, 2.35), (5.4, 3.9, 3.0)]; t0 = time.time()
ALB = {0: (.056, .025, .014), 18: (.053, .023, .013), 1: (.03, .13, .095), 12: (.005,) * 3, 21: (.004,) * 3, 23: (.004,) * 3, 24: (.004,) * 3, 25: (.75, .66, .5), 5: (.01,) * 3, 10: (.012,) * 3, 11: (.012,) * 3, 20: (.014, .010, .008), 19: (.014, .01, .008), 6: (.75, .66, .5), 14: (.7, .62, .5), 9: (.1, .1, .09)}
bpy.ops.wm.read_factory_settings(use_empty=True); w = gpu(int(arg[2]) if len(arg) > 2 else 192); s = bpy.context.scene; s.cycles.use_denoising = False; s.cycles.max_bounces = 5; s.cycles.sample_clamp_indirect = 6
def material(i):
    m = bpy.data.materials.new(str(i)); m.use_nodes = True; nt = m.node_tree; nt.nodes.clear(); d = nt.nodes.new('ShaderNodeBsdfDiffuse'); d.inputs[0].default_value = (*ALB.get(i, (.42, .29, .14)), 1); o = nt.nodes.new('ShaderNodeOutputMaterial'); nt.links.new(d.outputs[0], o.inputs[0]); return m
def mesh(name, V, F, N=None, idx=None, mats=()):
    me = bpy.data.meshes.new(name); me.vertices.add(len(V)); me.vertices.foreach_set('co', V.astype(np.float32).ravel()); me.loops.add(len(F) * 3); me.loops.foreach_set('vertex_index', F.astype(np.int32).ravel()); me.polygons.add(len(F)); me.polygons.foreach_set('loop_start', np.arange(0, len(F) * 3, 3, dtype=np.int32))
    for m in mats: me.materials.append(m)
    if idx is not None: me.polygons.foreach_set('material_index', idx.astype(np.int32))
    me.update(); o = bpy.data.objects.new(name, me); s.collection.objects.link(o)
    if N is not None: me.normals_split_custom_set_from_vertices(N.astype(np.float32))
    return o
VV, NN, FF, MM, span = [], [], [], [], []; o = 0
OUT = arg[1] == 'tray'
for name, p, W in lay(OUT):
    if p == 'glass': continue
    A = np.array(W); V = Z[p + '_v'] @ A[:3, :3].T + A[:3, 3]; VV.append(V); NN.append(Z[p + '_n'] @ A[:3, :3].T); FF.append(Z[p + '_f'] + o); MM.append(Z[p + '_m'][Z[p + '_f'][:, 0]]); span.append((p, o, o + len(V))); o += len(V)
V, N, F, M = map(np.concatenate, (VV, NN, FF, MM)); ids = np.unique(M); look_ = {int(x): i for i, x in enumerate(ids)}; allo = mesh('all', V, F, N, np.array([look_[int(x)] for x in M]), [material(int(x)) for x in ids]); allo.data.color_attributes.new('c', 'FLOAT_COLOR', 'POINT'); allo.data.color_attributes.active_color_index = 0
# flat sheets just above the big surfaces, each with a picture to fill
def ringed(r0, r1, z, half, n=96):
    a = np.linspace(0, TAU, n + 1); P = np.array([[(r * math.sin(x), r * math.cos(x), z) for x in a] for r in np.linspace(r0, r1, 5)]).reshape(-1, 3); q = np.arange(5 * (n + 1)).reshape(5, n + 1); A, B_, C_, D_ = q[:-1, :-1].ravel(), q[:-1, 1:].ravel(), q[1:, 1:].ravel(), q[1:, :-1].ravel(); return P, np.concatenate([np.stack([A, C_, B_], 1), np.stack([A, D_, C_], 1)]), half
def sheet(name, P, F, half):
    m = material({'deck': 1, 'disc': 10}[name]); img = bpy.data.images.new(name, 512, 512, float_buffer=True, alpha=False); n = m.node_tree.nodes.new('ShaderNodeTexImage'); n.image = img; m.node_tree.nodes.active = n; o = mesh(name, P, F, None, None, [m]); uv = o.data.uv_layers.new(name='u'); L = np.zeros(len(F) * 3, np.int32); o.data.loops.foreach_get('vertex_index', L); uv.data.foreach_set('uv', (P[L][:, :2] / (2 * half) + .5).astype(np.float32).ravel()); return o, img
flats = {'deck': sheet('deck', *ringed(1.10, 1.815, .0035, 1.85)), 'disc': sheet('disc', *ringed(0, 1.0, .1285, 1.02))}
nt = w.node_tree; bg = nt.nodes.get('Background') or nt.nodes.new('ShaderNodeBackground'); out = nt.nodes.get('World Output') or nt.nodes.new('ShaderNodeOutputWorld'); nt.links.new(bg.outputs[0], out.inputs[0]); env = nt.nodes.new('ShaderNodeTexEnvironment'); env.interpolation = 'Linear'; nt.links.new(env.outputs[0], bg.inputs[0])
sun = bpy.data.objects.new('sun', bpy.data.lights.new('sun', 'SUN')); sun.data.angle = .03; s.collection.objects.link(sun)
def bake(o, kind, d, i, img=None):
    for q in s.objects: q.select_set(q is o)
    bpy.context.view_layer.objects.active = o; k = dict(type=kind, target='IMAGE_TEXTURES' if img else 'VERTEX_COLORS', margin=6)
    if kind == 'DIFFUSE': k['pass_filter'] = {x for x, y in (('DIRECT', d), ('INDIRECT', i)) if y}
    bpy.ops.object.bake(**k)
    if img: a = np.zeros(512 * 512 * 4, np.float32); img.pixels.foreach_get(a); return a.reshape(512, 512, 4)[..., :3].copy()
    a = np.zeros(len(V) * 4, np.float32); allo.data.color_attributes[0].data.foreach_get('color', a); return a.reshape(-1, 4)[:, :3].copy()
res = []; maps = {k: [] for k in flats}; Y = np.array([.2126, .7152, .0722]); tint = []
for t in range(3):
    im = bpy.data.images.new(f'sky{t}', 512, 256, float_buffer=True); im.colorspace_settings.name = 'Non-Color'; im.pixels.foreach_set(np.fromfile(f'{D}/sky{t}.f32', np.float32)); im.update(); env.image = im; sun.rotation_euler = Vector(KEYS[t]).to_track_quat('Z', 'Y').to_euler(); sun.data.color = KEYC[t]; got = {}
    for name, (o, img) in [('all', (allo, None))] + ([] if OUT else list(flats.items())):
        for k, (ob, _) in flats.items(): ob.hide_render = k != name
        bg.inputs[1].default_value = 1; sun.hide_render = True; a = bake(o, 'DIFFUSE', True, True, img); bg.inputs[1].default_value = 0; sun.hide_render = False; sun.data.energy = math.pi; b = bake(o, 'DIFFUSE', False, True, img); got[name] = a + b
    l = got['all']; c = l[(l @ Y > np.percentile(l @ Y, 40))].mean(0); tint.append(c / (c @ Y)); res.append(l @ Y); [maps[k].append(got[k] @ Y) for k in flats if k in got]; print('time', t, 'tint', tint[-1].round(2), 'mid', np.percentile(l @ Y, [5, 50, 95]).round(3), round(time.time() - t0), 's', flush=True)
for k, (ob, _) in flats.items(): ob.hide_render = True
sun.hide_render = True; w.light_settings.distance = .30; ao = bake(allo, 'AO', 0, 0)[:, 0]
save = dict(np.load(D + '/light.npz')) if OUT else dict(tint=np.array(tint)); L = np.stack(res, 1)
for p in {q[0] for q in span}:
    r = [(a, b) for n, a, b in span if n == p]
    if p != 'horn' and (not OUT or p in ('tray', 'tab')): save[p + '_l'] = np.mean([L[a:b] for a, b in r], 0); save[p + '_a'] = np.mean([ao[a:b] for a, b in r], 0)
np.savez(D + '/light.npz', **save, **{'map_' + k: np.array(v)[:, ::1] for k, v in maps.items() if v}); print('done', round(time.time() - t0), 's')
