/**
 * Headless smoke test for the built wasm package.
 *
 *   node test/smoke.mjs      (run from web/, after ./build.sh)
 *
 * Uses the real npm entry point (`js/index.js`) and the real model files.
 */
import { readFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import path from 'node:path';

import { initTinyObj, STRIDE, NO_MATERIAL } from '../js/index.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const repo = path.resolve(here, '..', '..');

let failures = 0;
function check(cond, message) {
  if (!cond) {
    failures++;
    console.error(`FAIL: ${message}`);
  }
  return cond;
}

async function load(name) {
  return readFile(path.join(repo, 'models', name));
}

function checkShape(shapes, label) {
  for (const [i, shape] of shapes.entries()) {
    check(shape.vertices instanceof Float32Array, `${label}: shape ${i} vertices type`);
    check(
      shape.vertices.length === shape.triangleCount * 3 * STRIDE,
      `${label}: shape ${i} has ${shape.vertices.length} floats for ` +
        `${shape.triangleCount} triangles`,
    );
    let covered = 0;
    for (const [g, group] of shape.groups.entries()) {
      check(group.start === covered, `${label}: shape ${i} group ${g} start`);
      check(group.count > 0, `${label}: shape ${i} group ${g} empty`);
      covered += group.count;
    }
    check(covered === shape.triangleCount, `${label}: shape ${i} groups cover all triangles`);
    for (let v = 0; v < shape.vertices.length; v += STRIDE) {
      const nx = shape.vertices[v + 3];
      const ny = shape.vertices[v + 4];
      const nz = shape.vertices[v + 5];
      const len2 = nx * nx + ny * ny + nz * nz;
      check(len2 > 0.98 && len2 < 1.02, `${label}: shape ${i} corner ${v / STRIDE} normal`);
    }
  }
}

const tinyobj = await initTinyObj();

/* --- demo tessellation examples ---------------------------------------- */
for (const sample of ['concave', 'convex', 'collinear']) {
  const obj = await readFile(path.join(repo, 'web/demo/samples', `tess-${sample}.obj`));
  check(obj.length < 16000, `tess-${sample}: sample size`);
  const expected = obj.toString().split('\n').filter((line) => /^f\s/.test(line))
    .reduce((sum, line) => sum + line.trim().split(/\s+/).length - 3, 0);
  for (const tessellation of ['adaptive', 'ear', 'shape', 'area', 'quad']) {
    const { shapes } = tinyobj.parse(obj, { tessellation });
    check(shapes.reduce((sum, shape) => sum + shape.triangleCount, 0) === expected,
      `tess-${sample}: ${tessellation} triangle count`);
  }
  if (sample === 'convex') {
    const { shapes: ear } = tinyobj.parse(obj, { tessellation: 'ear' });
    const { shapes: shape } = tinyobj.parse(obj, { tessellation: 'shape' });
    check(ear[0].vertices.some((v, i) => v !== shape[0].vertices[i]),
      'SHAPE changes the convex sample triangulation');
  }
}

/* --- cube.obj + cube.mtl ------------------------------------------------- */
{
  const obj = await load('cube.obj');
  const mtl = await load('cube.mtl');
  const model = tinyobj.parse(obj, { mtl, mtlName: 'cube.mtl' });

  const tris = model.shapes.reduce((n, s) => n + s.triangleCount, 0);
  check(tris === 12, `cube: ${tris} triangles, want 12`);
  check(model.materials.length === 5, `cube: ${model.materials.length} materials, want 5`);
  check(model.materials.map((m) => m.name).join(',') === 'white,red,green,blue,light',
    `cube: material names ${model.materials.map((m) => m.name)}`);
  const white = model.materials[0];
  check(white.diffuse.join(',') === '1,1,1', `cube: white diffuse ${white.diffuse}`);
  const red = model.materials[1];
  check(red.diffuse.join(',') === '1,0,0', `cube: red diffuse ${red.diffuse}`);
  const groupMaterials = new Set(
    model.shapes.flatMap((s) => s.groups.map((g) => g.material)),
  );
  check(groupMaterials.has(1) && groupMaterials.has(2),
    `cube: expected red and green draw groups, got ${[...groupMaterials]}`);
  check(model.message === '', `cube: unexpected warnings: ${model.message}`);
  checkShape(model.shapes, 'cube');
}

/* --- texture filenames are surfaced from the .mtl ------------------------ */
{
  const obj = await load('issue-391.obj');
  const mtl = await load('issue-391.mtl');
  const model = tinyobj.parse(obj, { mtl, mtlName: 'issue-391.mtl' });
  const hasMap = model.materials.find((m) => m.name === 'has_map');
  check(hasMap?.textures.diffuse === 'test.png',
    `texture: has_map diffuse ${hasMap?.textures.diffuse}, want test.png`);
  const hasKd = model.materials.find((m) => m.name === 'has_kd');
  check(hasKd && Object.keys(hasKd.textures).length === 0,
    'texture: has_kd should have no map');
}

/* --- skin weights, skeleton lines, subd tags and corner vertex ids ------ */
{
  const obj = await load('skin-weight.obj');
  const model = tinyobj.parse(obj);
  check(model.skinWeights.length === 7,
    `skin: ${model.skinWeights.length} vw records, want 7`);
  check(model.skinWeights[1].joints.length === 2 &&
        model.skinWeights[1].joints[0].id === 0 &&
        Math.abs(model.skinWeights[1].joints[0].weight - 0.5) < 1e-6,
    `skin: vw 1 ${JSON.stringify(model.skinWeights[1])}`);
  check(Array.from(model.shapes[0].cornerVertices.slice(0, 3)).join(',') === '0,1,2',
    'skin: corner vertex ids');

  const rig = tinyobj.parse(
    await readFile(path.join(repo, 'fuzzer', 'corpus', 'skel', 'rig.obj')),
  );
  check(rig.skelLines.length === 6,
    `skel: ${rig.skelLines.length} lines, want 6`);
  check(rig.skelLines[0].startsWith('skel_joint hips'),
    `skel: first line ${rig.skelLines[0]}`);

  const sub = tinyobj.parse(
    await readFile(path.join(repo, 'fuzzer', 'corpus', 'subd', 'box.obj')),
  );
  check(sub.shapes[0].tagLines.some((line) => line.startsWith('t interpolateboundary')),
    'subd: tag lines missing');
}

/* --- MaterialX-in-MTL lines are surfaced -------------------------------- */
{
  const obj = new TextEncoder().encode(
    'mtllib basic.mtl\nv 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\nusemtl painted metal.001\n',
  );
  const mtl = await readFile(
    path.join(repo, 'fuzzer', 'corpus', 'mtlx', 'basic.mtl'),
  );
  const model = tinyobj.parse(obj, { mtl, mtlName: 'basic.mtl' });
  const material = model.materials.find((m) =>
    m.mtlxLines.some((line) => line.startsWith('mtlx_surface')),
  );
  check(material?.mtlxLines.some((line) => line.includes('open_pbr_surface')) === true,
    'mtlx: surface line missing');
  check(material?.mtlxLines.some((line) => line.startsWith('mtlx_input')) === true,
    'mtlx: input line missing');
}

/* --- cornell_box.obj, mtl name omitted ---------------------------------- */
{
  const obj = await load('cornell_box.obj');
  const mtl = await load('cornell_box.mtl');
  const model = tinyobj.parse(obj, { mtl });
  const tris = model.shapes.reduce((n, s) => n + s.triangleCount, 0);
  check(tris === 36, `cornell: ${tris} triangles, want 36`);
  check(model.materials.length === 5, `cornell: ${model.materials.length} materials`);
  checkShape(model.shapes, 'cornell');
}

/* --- n-gon: one 10-gon must tessellate into n-2 = 8 triangles ----------- */
{
  const obj = await load('issue-319-003.obj');
  const model = tinyobj.parse(obj);
  const tris = model.shapes.reduce((n, s) => n + s.triangleCount, 0);
  check(tris === 8, `issue-319-003: ${tris} triangles, want 8`);
  checkShape(model.shapes, 'issue-319-003');
}

/* --- quads with texcoords ----------------------------------------------- */
{
  const obj = await load('issue-295-trianguation-failure.obj');
  const model = tinyobj.parse(obj);
  const tris = model.shapes.reduce((n, s) => n + s.triangleCount, 0);
  check(tris > 0, 'issue-295: no triangles');
  checkShape(model.shapes, 'issue-295');
  let uvSeen = 0;
  for (const shape of model.shapes) {
    for (let v = 0; v < shape.vertices.length; v += STRIDE) {
      const u = shape.vertices[v + 6];
      const w = shape.vertices[v + 7];
      check(u >= -0.001 && u <= 1.001, `issue-295: u ${u} out of range`);
      check(w >= -0.001 && w <= 1.001, `issue-295: v ${w} out of range`);
      if (u !== 0 || w !== 0) uvSeen++;
    }
  }
  check(uvSeen > 0, 'issue-295: no texcoords decoded');
}

/* --- string input + mtl-less object ------------------------------------- */
{
  const model = tinyobj.parse('v 0 0 0\nv 1 0 0\nv 0 1 0\nv 0 0 1\nf 1 2 3\nf 1 2 4\n');
  check(model.shapes.length === 1, `inline: ${model.shapes.length} shapes, want 1`);
  check(model.shapes[0].triangleCount === 2, 'inline: triangle count');
  check(model.shapes[0].groups.length === 1, 'inline: group count');
  check(model.shapes[0].groups[0].material === NO_MATERIAL,
    `inline: material id ${model.shapes[0].groups[0].material}`);
  checkShape(model.shapes, 'inline');
}

/* --- failures surface as thrown errors ---------------------------------- */
{
  let threw = false;
  try {
    tinyobj.parse(new Uint8Array());
  } catch (error) {
    threw = /empty/i.test(error.message);
  }
  check(threw, 'empty input should throw');

  let result = null;
  try {
    tinyobj.parse('mtllib nope.mtl\nv 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n', {
      mtl: new TextEncoder().encode(''),
      mtlName: 'nope.mtl',
    });
  } catch (error) {
    result = error;
  }
  check(result === null || result instanceof Error, 'malformed mtl should not crash');

  try {
    tinyobj.parse('f 1 2 3\nf 4 5 6\n');
  } catch (error) {
    check(error.result !== undefined, 'error.result should carry the C result code');
    check(error.message.length > 0, 'error.message should be populated');
  }
}

/* --- handle reuse ------------------------------------------------------- */
{
  const obj = await load('cube.obj');
  for (let i = 0; i < 25; i++) {
    const model = tinyobj.parse(obj);
    check(model.shapes.length > 0, `iter ${i}: empty result`);
  }
}

tinyobj.dispose();

if (failures) {
  console.error(`\n${failures} check(s) failed`);
  process.exit(1);
}
console.log('smoke: all checks passed');
