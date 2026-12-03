import Obj.C0.Run2dScanFull

namespace Obj.C0

open Obj.C0.Gen

/-! Public run2d names now denote the scan-enabled layout: the program carries
`pointInTriFunc`/`blockedScanFunc` ahead of `fanLoop`, `run2dTopFunc` takes the
reflex pointer in local 89, and `run2d_refines` is the scan refinement.  The
legacy (no-scan) versions keep their `*Legacy` names in `Run2dFull.lean`. -/

def fid_fanTop : Nat := fid_fanTopScan
def fid_run2dTop : Nat := fid_run2dTopScan
def run2dTopFunc : Func := run2dTopFuncScan
def run2dFullProg : Prog := run2dScanProg

def run2d_refines := @run2d_refines_reach

end Obj.C0
