/** Floats per triangle corner: x y z nx ny nz u v. */
export declare const STRIDE: 8;

/** Material id for faces without a valid `usemtl`. */
export declare const NO_MATERIAL: number;

/** Texture slot names, in the order used by the C ABI. */
export declare const TEXTURE_SLOTS: readonly string[];

/** Emscripten module instance produced by the factory. */
export interface TinyObjModule {
  _malloc(size: number): number;
  _free(ptr: number): void;
  HEAPU8: Uint8Array;
  HEAPU32: Uint32Array;
  HEAPF32: Float32Array;
  UTF8ToString(ptr: number): string;
  _tobjw_load_memory(
    obj: number,
    objLen: number,
    mtl: number,
    mtlLen: number,
    mtlName: number,
    flags: number,
  ): number;
  _tobjw_destroy(handle: number): void;
  _tobjw_last_message(): number;
  _tobjw_version(): number;
  _tobjw_num_shapes(handle: number): number;
  _tobjw_num_materials(handle: number): number;
  _tobjw_shape_desc(handle: number, shape: number, out: number): number;
  _tobjw_material(handle: number, material: number, out: number): number;
  _tobjw_material_name(handle: number, material: number): number;
  _tobjw_material_texname(handle: number, material: number, slot: number): number;
  _tobjw_corner_vertex(handle: number, shape: number, corner: number, out: number): number;
  _tobjw_num_skin_weights(handle: number): number;
  _tobjw_skin_weight(handle: number, index: number, vertexOut: number, jointsOut: number, weightsOut: number, maxJoints: number): number;
  _tobjw_num_skel_lines(handle: number): number;
  _tobjw_skel_line(handle: number, index: number): number;
  _tobjw_num_tag_lines(handle: number, shape: number): number;
  _tobjw_tag_line(handle: number, shape: number, index: number): number;
  _tobjw_num_mtlx_lines(handle: number, material: number): number;
  _tobjw_mtlx_line(handle: number, material: number, index: number): number;
}

/** Options forwarded to the Emscripten factory. */
export interface TinyObjInitOptions {
  /** Resolve `tinyobj.wasm` when it is not next to the JS glue. */
  locateFile?: (path: string, prefix: string) => string;
  /** Copy of the wasm binary, e.g. when bundling with `?url` imports. */
  wasmBinary?: ArrayBuffer | Uint8Array;
  print?: (text: string) => void;
  printErr?: (text: string) => void;
}

export type Source = string | Uint8Array | ArrayBuffer | ArrayBufferView;

export interface ParseOptions {
  /** Polygon tessellation mode. Defaults to adaptive. Output is always triangles. */
  tessellation?: 'adaptive' | 'ear' | 'shape' | 'area' | 'quad';
  /** `.mtl` source. Only consulted when the `.obj` references `mtllib`. */
  mtl?: Source | null;
  /**
   * `.mtl` file name, compared case-insensitively against the basename of each
   * `mtllib` reference. Empty (default) accepts any reference.
   */
  mtlName?: string;
}

export interface Group {
  /** Index into `Model.materials`, or `NO_MATERIAL`. */
  material: number;
  /** First triangle of the run. */
  start: number;
  /** Triangles in the run; always > 0. */
  count: number;
}

export interface JointWeight {
  id: number;
  weight: number;
}

export interface SkinWeight {
  vertexId: number;
  joints: JointWeight[];
}

export interface Shape {
  name: string;
  /** Non-indexed interleaved corners, `STRIDE` floats each. */
  vertices: Float32Array;
  /** Original file vertex id for each emitted corner. */
  cornerVertices: Uint32Array;
  triangleCount: number;
  /** Contiguous, ascending, covering every triangle exactly once. */
  groups: Group[];
  /** Verbatim subdivision `t` tag lines of this mesh. */
  tagLines: string[];
}

/** Texture filenames by map kind, only for slots present in the .mtl. */
export type MaterialTextures = Partial<
  Record<
    | 'diffuse' | 'ambient' | 'specular' | 'specularHighlight' | 'emissive'
    | 'normal' | 'bump' | 'alpha' | 'roughness' | 'metallic'
    | 'displacement' | 'reflection',
    string
  >
>;

export interface Material {
  name: string;
  diffuse: [number, number, number];
  emissive: [number, number, number];
  dissolve: number;
  shininess: number;
  ior: number;
  illum: number;
  roughness: number;
  metallic: number;
  textures: MaterialTextures;
  /** Verbatim MaterialX-in-MTL lines of this material. */
  mtlxLines: string[];
}

export interface Model {
  shapes: Shape[];
  materials: Material[];
  /** `vw` skin weights, file-global vertex ids. */
  skinWeights: SkinWeight[];
  /** Verbatim `skel_*` lines describing the skeleton. */
  skelLines: string[];
  /** Parser warnings, "" when the load was clean. */
  message: string;
}

export class TinyObj {
  constructor(module: TinyObjModule);
  readonly module: TinyObjModule;
  readonly disposed: boolean;
  parse(source: Source, options?: ParseOptions): Model;
  dispose(): void;
}

export declare function initTinyObj(
  options?: TinyObjInitOptions,
): Promise<TinyObj>;

declare const createTinyObj: (
  options?: TinyObjInitOptions,
) => Promise<TinyObjModule>;

export default createTinyObj;
