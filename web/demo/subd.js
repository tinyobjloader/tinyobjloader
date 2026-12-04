/**
 * Subdivision preview for the demo. The loader exposes the `t` tags verbatim;
 * this module summarizes them and applies Loop refinement to welded vertices,
 * honouring creases and corners. Material groups stay contiguous, and skin
 * weights are interpolated alongside the corner attributes.
 */

const STRIDE = 8; // must match STRIDE in js/index.js

function normalizeNormal(attr) {
  const length = Math.hypot(attr[3], attr[4], attr[5]);
  if (length > 1e-8) {
    attr[3] /= length;
    attr[4] /= length;
    attr[5] /= length;
  }
  return attr;
}

export function parseSubdTags(lines = []) {
  const info = {
    scheme: 'catmark',
    creases: 0,
    corners: 0,
    holes: 0,
    boundary: null,
    count: lines.length,
    creaseMap: new Map(),
    cornerSet: new Set(),
    holeSet: new Set(),
  };
  for (const raw of lines) {
    const token = String(raw).trim().split(/\s+/);
    if (token[0] !== 't' || token.length < 4) continue;
    const counts = token[2].split('/').map(Number);
    const ni = counts[0] | 0;
    const nf = counts[1] | 0;
    if (token[1] === 'scheme') {
      info.scheme = token[token.length - 1];
    } else if (token[1] === 'interpolateboundary') {
      info.boundary = Number(token[token.length - 1]);
    } else if (token[1] === 'crease') {
      const ints = token.slice(3, 3 + ni).map(Number);
      const sharpCount = nf === 1 ? 1 : ni;
      const sharp = token.slice(3 + ni, 3 + ni + sharpCount).map(Number);
      for (let k = 0; k < Math.floor(ni / 2); k++) {
        const a = ints[2 * k];
        const b = ints[2 * k + 1];
        info.creaseMap.set(
          `${Math.min(a, b)}-${Math.max(a, b)}`,
          sharp[nf === 1 ? 0 : k],
        );
      }
      info.creases += Math.floor(ni / 2);
    } else if (token[1] === 'corner') {
      for (let k = 0; k < ni; k++) info.cornerSet.add(Number(token[3 + k]));
      info.corners += ni;
    } else if (token[1] === 'hole') {
      for (let k = 0; k < ni; k++) info.holeSet.add(Number(token[3 + k]));
      info.holes += ni;
    }
  }
  return info;
}

const edgeKey = (a, b) => (a < b ? `${a}-${b}` : `${b}-${a}`);

export function subdivideShape(shape, levels, maxTriangles = 2_000_000) {
  const tags = parseSubdTags(shape.tagLines);
  let state = { creases: tags.creaseMap, corners: tags.cornerSet };
  let result = shape;
  for (let i = 0; i < levels; i++) {
    if (result.triangleCount * 4 > maxTriangles) break;
    ({ shape: result, state } = subdivideOnce(result, state));
  }
  return result;
}

function weld(shape) {
  const lookup = new Map();
  const ids = [];
  const attrSums = [];
  const attrCounts = [];
  const firstUv = [];
  const skinSums = [];
  const skinCounts = [];
  const triangles = [];
  for (let tri = 0; tri < shape.triangleCount; tri++) {
    const local = [];
    for (let k = 0; k < 3; k++) {
      const corner = tri * 3 + k;
      const id = shape.cornerVertices[corner];
      let index = lookup.get(id);
      if (index === undefined) {
        index = ids.length;
        lookup.set(id, index);
        ids.push(id);
        attrSums.push(new Float64Array(6));
        attrCounts.push(0);
        firstUv.push(null);
        skinSums.push(shape.cornerSkin ? new Float64Array(8) : null);
        skinCounts.push(0);
      }
      const attr = shape.vertices.subarray(corner * STRIDE, (corner + 1) * STRIDE);
      for (let i = 0; i < 6; i++) attrSums[index][i] += attr[i];
      if (!firstUv[index]) firstUv[index] = [attr[6], attr[7]];
      attrCounts[index]++;
      if (shape.cornerSkin) {
        const skin = shape.cornerSkin.subarray(corner * 8, corner * 8 + 8);
        for (let i = 0; i < 8; i++) skinSums[index][i] += skin[i];
        skinCounts[index]++;
      }
      local.push(index);
    }
    triangles.push(local);
  }
  const attrs = attrSums.map((sum, index) => {
    const out = new Float32Array(STRIDE);
    const count = attrCounts[index] || 1;
    for (let i = 0; i < 6; i++) out[i] = sum[i] / count;
    if (firstUv[index]) {
      out[6] = firstUv[index][0];
      out[7] = firstUv[index][1];
    }
    // normalize normal
    const len = Math.hypot(out[3], out[4], out[5]);
    if (len > 1e-8) {
      out[3] /= len;
      out[4] /= len;
      out[5] /= len;
    }
    return out;
  });
  const skins = skinSums.map((sum, index) => {
    if (!sum) return null;
    const count = skinCounts[index] || 1;
    const out = new Float32Array(8);
    for (let i = 0; i < 8; i++) out[i] = sum[i] / count;
    // renormalize weights
    const total = out[4] + out[5] + out[6] + out[7];
    if (total > 0) {
      for (let i = 4; i < 8; i++) out[i] /= total;
    }
    return out;
  });
  return { ids, attrs, skins, triangles };
}

function mixSkin(entries) {
  const weights = new Map();
  for (const [skin, factor] of entries) {
    if (!skin) return null;
    for (let j = 0; j < 4; j++) {
      const w = skin[4 + j] * factor;
      if (w > 0) weights.set(skin[j], (weights.get(skin[j]) || 0) + w);
    }
  }
  const top = [...weights].sort((x, y) => y[1] - x[1]).slice(0, 4);
  const total = top.reduce((n, [, w]) => n + w, 0);
  const out = new Float32Array(8);
  top.forEach(([joint, w], j) => {
    out[j] = joint;
    out[4 + j] = total > 0 ? w / total : 0;
  });
  return out;
}

function combine(terms) {
  const out = new Float32Array(STRIDE);
  for (const [attr, factor] of terms) {
    for (let k = 0; k < STRIDE; k++) out[k] += attr[k] * factor;
  }
  return normalizeNormal(out);
}

function lerp(a, b, t) {
  return combine([[a, 1 - t], [b, t]]);
}

/**
 * One Loop step on the welded mesh. Edge sharpness follows the semi-sharp
 * rule: a sharpness s >= 1 refines as a crease and its children carry s - 1;
 * 0 < s < 1 blends between the smooth and crease rules. Boundary edges are
 * infinitely sharp. Children get fresh ids so the next level welds correctly.
 */
function subdivideOnce(shape, state) {
  const { ids, attrs, skins, triangles } = weld(shape);
  const nv = ids.length;
  const neighbors = attrs.map(() => new Set());
  const edges = new Map();
  for (const tri of triangles) {
    for (let k = 0; k < 3; k++) {
      const a = tri[k];
      const b = tri[(k + 1) % 3];
      const key = edgeKey(a, b);
      let edge = edges.get(key);
      if (!edge) {
        edge = { a, b, opposite: [], index: edges.size };
        edges.set(key, edge);
      }
      edge.opposite.push(tri[(k + 2) % 3]);
      neighbors[a].add(b);
      neighbors[b].add(a);
    }
  }
  for (const edge of edges.values()) {
    edge.sharpness =
      edge.opposite.length !== 2
        ? Infinity
        : state.creases.get(edgeKey(ids[edge.a], ids[edge.b])) || 0;
  }
  const edgeOf = (a, b) => edges.get(edgeKey(a, b));

  const vertexPoints = attrs.map((attr, v) => {
    const adjacent = [...neighbors[v]];
    if (!adjacent.length) return attr.slice();
    const n = adjacent.length;
    const beta = n === 3 ? 3 / 16 : 3 / (8 * n);
    const smooth = combine([[attr, 1 - n * beta], ...adjacent.map((o) => [attrs[o], beta])]);
    const sharp = adjacent.filter((o) => edgeOf(v, o).sharpness > 0);
    if (state.corners.has(ids[v]) || sharp.length > 2) return attr.slice();
    if (sharp.length < 2) return smooth;
    const crease = combine([[attr, 0.75], [attrs[sharp[0]], 0.125], [attrs[sharp[1]], 0.125]]);
    const s = Math.min(
      1,
      (Math.min(edgeOf(v, sharp[0]).sharpness, 10) + Math.min(edgeOf(v, sharp[1]).sharpness, 10)) / 2,
    );
    return s >= 1 ? crease : lerp(smooth, crease, s);
  });

  const edgePoints = [];
  const edgeSkins = [];
  for (const edge of edges.values()) {
    const mid = combine([[attrs[edge.a], 0.5], [attrs[edge.b], 0.5]]);
    let point = mid;
    if (edge.sharpness < 1) {
      const smooth = combine([
        [attrs[edge.a], 0.375],
        [attrs[edge.b], 0.375],
        [attrs[edge.opposite[0]], 0.125],
        [attrs[edge.opposite[1]], 0.125],
      ]);
      point = edge.sharpness > 0 ? lerp(smooth, mid, edge.sharpness) : smooth;
    }
    edgePoints[edge.index] = point;
    edgeSkins[edge.index] = mixSkin([[skins[edge.a], 0.5], [skins[edge.b], 0.5]]);
  }

  const creases = new Map();
  const corners = new Set();
  for (const v of state.corners) {
    const index = ids.indexOf(v);
    if (index >= 0) corners.add(index);
  }
  for (const edge of edges.values()) {
    const child = edge.sharpness - 1;
    if (child > 0 && Number.isFinite(child)) {
      creases.set(edgeKey(edge.a, nv + edge.index), child);
      creases.set(edgeKey(edge.b, nv + edge.index), child);
    }
  }

  const triCount = shape.triangleCount * 4;
  const outVertices = new Float32Array(triCount * 3 * STRIDE);
  const outCorners = new Uint32Array(triCount * 3);
  const outSkin = shape.cornerSkin ? new Float32Array(triCount * 3 * 8) : null;
  let outTri = 0;
  const point = (v) => (v < nv ? vertexPoints[v] : edgePoints[v - nv]);
  const skinOf = (v) => (v < nv ? skins[v] : edgeSkins[v - nv]);
  const emit = (verts) => {
    verts.forEach((v, k) => {
      const dst = outTri * 3 + k;
      outVertices.set(point(v), dst * STRIDE);
      outCorners[dst] = v;
      const skin = skinOf(v);
      if (outSkin && skin) outSkin.set(skin, dst * 8);
    });
    outTri++;
  };

  const groups = shape.groups.map((group) => {
    const start = outTri;
    for (let tri = group.start; tri < group.start + group.count; tri++) {
      const [a, b, c] = triangles[tri];
      const ab = nv + edgeOf(a, b).index;
      const bc = nv + edgeOf(b, c).index;
      const ca = nv + edgeOf(c, a).index;
      emit([a, ab, ca]);
      emit([ab, b, bc]);
      emit([ca, bc, c]);
      emit([ab, bc, ca]);
    }
    return { ...group, start, count: outTri - start };
  });

  const result = {
    ...shape,
    vertices: outVertices,
    cornerVertices: outCorners,
    triangleCount: outTri,
    groups,
  };
  if (shape.cornerSkin) result.cornerSkin = outSkin;
  return { shape: result, state: { creases, corners } };
}
