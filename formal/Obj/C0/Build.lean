namespace Obj.C0

/-- Build configuration of the modelled C: `true` = `TOBJ_TESS_USE_FMA` (fused
`orient2d` and signed area), `false` = the default unfused build.  This mirrors the C
`#ifdef`: every definition that differs between the builds selects on this flag, and the
refinement lemmas are proved for both values.  `formal/tools/check.sh` checks the whole
library under both settings. -/
def fusedBuild : Bool := true

end Obj.C0
