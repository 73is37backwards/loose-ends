"""Blender, for looking and for baking. blender -b --factory-startup -P scene.py -- folder look time az el dist width height out.png [tx ty tz]"""
import bpy, sys, math, numpy as np
from mathutils import Vector, Matrix
arg = sys.argv[sys.argv.index('--') + 1:]; D = arg[0]; Z = np.load(D + '/parts.npz'); TAU = 2 * math.pi
A0, RAIL, PIVOT, CR = -3 / 14, 1.26, .345, .345; HOME = [A0, A0 + 1 / 7, A0 + 3 / 7]
turn = lambda a: Matrix.Rotation(-a * TAU, 4, 'Z'); T = lambda *v: Matrix.Translation(Vector(v)); zc = -.351
TABS = [.51 + .02644 * (4 - i) + (.007 if i < 2 else -.007 if i > 6 else 0) for i in range(9)]   # as in engine.js
def lay(out=False):
    """where each part stands: name, part, matrix. out: with the tray of the keys"""
    L = [('static', 'static', Matrix()), ('platter', 'platter', Matrix()), ('stem', 'stem', Matrix()), ('glass', 'glass', Matrix())]
    for j, h in enumerate(HOME): L += [(f'{p}{j}', p, turn(h)) for p in ('carriage', 'arm', 'horn')]
    for m, p, v in zip((.66175, .72225, .308), (.0165, .0165, .0468), (.5, .5, .5)): a = m + p * (1 - 2 * v); L.append((f'cap{m}', 'cap', T(math.sin(a * TAU) * 1.597, math.cos(a * TAU) * 1.597, 0)))
    L.append(('crank', 'crank', T(math.sin(CR * TAU) * 1.830, math.cos(CR * TAU) * 1.830, -.300) @ turn(CR) @ Matrix.Rotation(-.9, 4, 'Y') @ Matrix.Scale(1.25, 4)))
    fr = lambda x, z, y=-1.58: T(x, y, zc - .035 + z) @ Matrix.Rotation(math.pi / 2, 4, 'X'); L += [('gear1', 'gear1', fr(-.250, 0)), ('gear2', 'gear2', fr(-.068, .026) ), ('gear3', 'gear3', fr(.052, .008)), ('gov', 'gov', T(.25, -1.58, zc - .097) @ Matrix.Rotation(math.pi / 2, 4, 'Y'))]
    for i in range(7): a = (.5 + (3 - i) * .25 / 7) * TAU; L.append((f'bead{i}', 'bead', T(math.sin(a) * 1.863, math.cos(a) * 1.863, .088)))
    if out: L.append(('tray', 'tray', T(0, -.42, 0))); L += [(f'tab{i}', 'tab', T(0, -.42, 0) @ turn(a) @ T(0, 1.838, -.600) @ Matrix.Rotation(-.49, 4, 'X')) for i, a in enumerate(TABS)]
    return L
C = {0: ((.13, .052, .02), 0, .3), 18: ((.11, .042, .016), 0, .35), 1: ((.02, .11, .085), .85, .3), 2: ((.9, .56, .22), 1, .2), 3: ((.9, .56, .22), 1, .3), 16: ((.85, .55, .25), 1, .35), 17: ((.9, .58, .24), 1, .25), 4: ((.7, .69, .67), 1, .2), 5: ((.01, .01, .01), 0, .5), 6: ((.72, .62, .45), 0, .35), 7: ((.05, .1, .7), 0, .1), 8: None, 9: ((.9, .5, .1), 0, .4), 10: ((.012, .012, .013), 0, .22), 11: ((.012, .012, .013), 0, .3), 12: ((.012, .012, .013), 0, .08), 13: ((.035, .055, .058), 0, .8), 14: ((.7, .62, .5), 0, .6), 15: ((.6, .02, .02), 0, .2), 19: ((.02, .02, .02), 0, .9), 20: ((.01, .008, .006), 0, .8), 21: ((.006, .006, .007), 0, .1), 23: ((.006, .006, .007), 0, .1), 24: ((.006, .006, .007), 0, .1), 25: ((.72, .62, .45), 0, .35)}
def build():
    bpy.ops.wm.read_factory_settings(use_empty=True); mats = {}
    for i, c in C.items():
        m = bpy.data.materials.new(str(i)); m.use_nodes = True; nt = m.node_tree; b = nt.nodes.get('Principled BSDF')
        if not b: b = nt.nodes.new('ShaderNodeBsdfPrincipled'); o = nt.nodes.new('ShaderNodeOutputMaterial'); nt.links.new(b.outputs[0], o.inputs[0])
        if c: b.inputs['Base Color'].default_value = (*c[0], 1); b.inputs['Metallic'].default_value = c[1]; b.inputs['Roughness'].default_value = c[2]
        else: b.inputs['Transmission Weight'].default_value = 1; b.inputs['Roughness'].default_value = 0; b.inputs['IOR'].default_value = 1.1
        if i in (0, 1, 18): b.inputs['Coat Weight'].default_value = 1; b.inputs['Coat Roughness'].default_value = .08
        mats[i] = m
    obs = {}
    for name, part, W in lay():
        V, F, m = Z[part + '_v'], Z[part + '_f'], Z[part + '_m']; me = bpy.data.meshes.new(name); me.vertices.add(len(V)); me.vertices.foreach_set('co', V.astype(np.float32).ravel()); me.loops.add(len(F) * 3); me.loops.foreach_set('vertex_index', F.astype(np.int32).ravel()); me.polygons.add(len(F)); me.polygons.foreach_set('loop_start', np.arange(0, len(F) * 3, 3, dtype=np.int32)); u = np.unique(m); idx = {int(x): i for i, x in enumerate(u)}
        for x in u: me.materials.append(mats[int(x)])
        me.polygons.foreach_set('material_index', np.array([idx[int(x)] for x in m[F[:, 0]]], np.int32)); me.update(); me.validate(); me.normals_split_custom_set_from_vertices(Z[part + '_n'].astype(np.float32)); o = bpy.data.objects.new(name, me); bpy.context.scene.collection.objects.link(o); o.matrix_world = W; obs[name] = o
    return obs, mats
def area(loc, to, sx, sy, power, col):
    l = bpy.data.lights.new('l', 'AREA'); l.shape = 'RECTANGLE'; l.size = sx; l.size_y = sy; l.energy = power; l.color = col; o = bpy.data.objects.new('l', l); bpy.context.scene.collection.objects.link(o); o.location = loc; o.rotation_euler = (Vector(to) - Vector(loc)).to_track_quat('-Z', 'Y').to_euler(); return o
def gpu(samples):
    s = bpy.context.scene; s.render.engine = 'CYCLES'; p = bpy.context.preferences.addons['cycles'].preferences
    try: p.compute_device_type = 'METAL'; p.get_devices(); [setattr(d, 'use', d.type == 'METAL') for d in p.devices]; s.cycles.device = 'GPU'
    except Exception as e: print('no gpu', e)
    s.cycles.samples = samples; s.cycles.use_denoising = True; w = bpy.data.worlds.new('w'); s.world = w; w.use_nodes = True; return w
def world(w, col, k):
    b = w.node_tree.nodes.get('Background') or w.node_tree.nodes.new('ShaderNodeBackground'); o = w.node_tree.nodes.get('World Output') or w.node_tree.nodes.new('ShaderNodeOutputWorld'); w.node_tree.links.new(b.outputs[0], o.inputs[0]); b.inputs[0].default_value = (*col, 1); b.inputs[1].default_value = k
if __name__ == '__main__' and len(arg) > 1 and arg[1] == 'look':
    time, az, el, dist, w_, h_ = arg[2], *map(float, arg[3:8]); tx, ty, tz = map(float, arg[9:12]) if len(arg) > 11 else (0, 0, .1); obs, mats = build(); w = gpu(48); s = bpy.context.scene
    if time == 'dusk': world(w, (.10, .13, .2), .5); area((-7, 5, 4.2), (0, 0, 0), 1.6, 2.2, 1500, (1, .56, .25)); area((5, -6, 6), (0, 0, 0), 5, 5, 130, (.6, .75, 1))
    elif time == 'night': world(w, (.03, .045, .08), .4); area((.6, 1.2, 5.6), (0, 0, 0), .8, .8, 330, (1, .72, .42))
    else: world(w, (.3, .32, .4), .6); area((7, 4, 4), (0, 0, 0), 2, 2.5, 1100, (1, .74, .6)); area((-5, -5, 6), (0, 0, 0), 5, 5, 200, (.6, .75, 1))
    cam = bpy.data.cameras.new('c'); co = bpy.data.objects.new('c', cam); s.collection.objects.link(co); s.camera = co; cam.lens_unit = 'FOV'; cam.angle = .52; t = Vector((tx, ty, tz)); e = t + Vector((math.sin(az) * math.cos(el), -math.cos(az) * math.cos(el), math.sin(el))) * dist; co.location = e; co.rotation_euler = (t - e).to_track_quat('-Z', 'Y').to_euler()
    s.render.resolution_x, s.render.resolution_y = int(w_), int(h_); s.view_settings.view_transform = 'AgX'; s.render.filepath = arg[8]; bpy.ops.render.render(write_still=True)
