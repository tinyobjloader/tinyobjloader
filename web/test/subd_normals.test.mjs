/**
 * Regression test for subdivision normals.
 *
 *   node test/subd_normals.test.mjs
 */
import { subdivideShape } from '../demo/subd.js';

const STRIDE = 8;
let failures = 0;
function check(cond, message) {
  if (!cond) {
    failures++;
    console.error(`FAIL: ${message}`);
  }
  return cond;
}

// Two triangles sharing vertex 0, with differing per-corner normals. Before the
// fix, weld() kept only the first corner's normal for the shared vertex.
const vertices = new Float32Array([
  // tri 0
  0, 0, 0,  0, 0, 1,  0, 0,
  1, 0, 0,  1, 0, 0,  1, 0,
  0, 1, 0,  0, 1, 0,  0, 1,
  // tri 1
  0, 0, 0,  0, 0, -1, 0, 0,
  0, 0, 1,  0, 0, 1,  0, 0,
  0, 1, 0,  0, 1, 0,  0, 1,
]);
const shape = {
  vertices,
  cornerVertices: new Uint32Array([0, 1, 2, 0, 3, 2]),
  triangleCount: 2,
  groups: [{ material: 0, start: 0, count: 2 }],
  tagLines: [],
};

const out = subdivideShape(shape, 1);
check(out.triangleCount === 8, `subdiv: ${out.triangleCount} tris, want 8`);
let bad = 0;
for (let i = 0; i < out.vertices.length; i += STRIDE) {
  const nx = out.vertices[i + 3];
  const ny = out.vertices[i + 4];
  const nz = out.vertices[i + 5];
  if (!Number.isFinite(nx) || !Number.isFinite(ny) || !Number.isFinite(nz)) bad++;
  const len2 = nx * nx + ny * ny + nz * nz;
  if (len2 < 0.98 || len2 > 1.02) bad++;
}
check(bad === 0, `subdiv: ${bad} bad normals`);

// --- skinning is interpolated alongside geometry ---------------------------
{
  const vertices = new Float32Array([
    0, 0, 0,  0, 0, 1,  0, 0,
    1, 0, 0,  1, 0, 0,  1, 0,
    0, 1, 0,  0, 1, 0,  0, 1,
    0, 0, 0,  0, 0, -1, 0, 0,
    0, 0, 1,  0, 0, 1,  0, 0,
    0, 1, 0,  0, 1, 0,  0, 1,
  ]);
  const skin = new Float32Array(2 * 3 * 8);
  // joint 0 weight 1 for first tri, joint 1 weight 1 for second
  for (let c = 0; c < 3; c++) {
    skin[c * 8 + 0] = 0; skin[c * 8 + 4] = 1;
  }
  for (let c = 3; c < 6; c++) {
    skin[c * 8 + 0] = 1; skin[c * 8 + 4] = 1;
  }
  const shape = {
    vertices,
    cornerVertices: new Uint32Array([0, 1, 2, 0, 3, 2]),
    triangleCount: 2,
    groups: [{ material: 0, start: 0, count: 2 }],
    tagLines: [],
    cornerSkin: skin,
  };
  const out = subdivideShape(shape, 1);
  check(!!out.cornerSkin, 'skin: cornerSkin present after subdiv');
  check(out.cornerSkin.length === out.triangleCount * 3 * 8,
    `skin: length ${out.cornerSkin.length}`);
  let bad = 0;
  for (let c = 0; c < out.triangleCount * 3; c++) {
    let total = 0;
    for (let j = 4; j < 8; j++) total += out.cornerSkin[c * 8 + j];
    if (Math.abs(total - 1) > 1e-5) bad++;
  }
  check(bad === 0, `skin: ${bad} corners with non-unit weights`);
}

if (failures) {
  console.error(`\n${failures} check(s) failed`);
  process.exit(1);
}
console.log('subd_normals: all checks passed');