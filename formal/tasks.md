# Remaining formal verification tasks

> **Retired (2026-12):** `tobj_tess_run2d` was rewritten to use exact
> orientation predicates (no epsilon, no `relax`-scaled tolerance, no
> `tobj_point_in_tri` / `tobj_tess_update_reflex`). The hand-written C0
> models of the old ear loop (`Ear*`, `Run2d*` except the fan step,
> `Wired*`, `Gap4*`, `PolyTop*`, `PolyDispatch`, `PolyUnified`,
> `PolyN3Wire`/`PolyN4Wire` and their dependents) and the `epsdiff` probe
> were deleted with it. Every section below that cites those files describes
> the retired loop and is kept only as history. The replacement is `Obj/TessEar.lean` (schedule-level count, exact area
> conservation, and no flipped/degenerate triangles when every clip is a real
> ear) plus `tools/orientdiff.sh` (C `tobj_orient_sign` vs an exact `Int`
> oracle), and `Obj/TessDP.lean` (the small-face DP returns exactly the
> minimum-cost triangulation). Open: the geometric half of the two ears theorem (`Obj/TessEars.lean` proves two ears for any triangulation; that every simple polygon has an empty-triangle triangulation is assumed), and a MiniC refinement of the new loop
> against `Obj.TessEar.run`.
>
> **Also retired (2026-12):** the n==4 branch of `tobj_tess_polygon_core`
> now chooses the diagonal from exact `tobj_orient_sign` signs, not from
> `tobj_orient2d` values compared against `scale^2 * TOBJ_TESS_REL`. The C0
> n==4 models (`N4Decision`, `N4Split`, `N4Top`, `N4Callable`, `N4Bridge`,
> `PolyCore4*`) described the epsilon test and were deleted; `Obj/TessQuad.lean`
> specifies the exact choice. The n==3 status is now exact too
> (`tobj_orient_sign == 0`), and `tobj_orient2d` / `tobj_tess_scale2d` were
> removed with their refinement proofs (`ObjOrient2d`, `ObjScale2d`) and the
> C0 models built on them.
>
> **Also retired (2026-12):** `tobj_tess_project` no longer rotates into an
> in-plane basis around the first corner; it drops the axis of the largest
> normal component and copies the other two coordinates unchanged, so the
> exact predicates see the input's own collinearities. The C0 projection
> models (`ProjectionBasis`, `ProjectionLoop`, `ProjectPrefix*`,
> `ProjUnified`, `Newell`, `NormalSelect`, `NormalGiven`, `CoordMax*`,
> `BBoxFallback*`, and everything importing them: 39 files in all) were
> deleted.

This file tracks open gaps found by the audit of the Lean C0 formalization.
It is **not** a claim that the current proofs are unsound: every instruction in
the canonical programs is covered by a `StepCall` / `RunsCall` /
`BlockRunsCall` proof, and all checks are green. The items below are fidelity
and integration gaps relative to the C implementation.

## Completed before this file was created

- `ear_mem_loop` fold and substitution into `run2d_refines`.
- Advanced-`k` postcondition (`kFold K ko (n - 2)`) at `run2d_refines` and
  `poly_top_refines`.
- Exact emitted-triangle output block for the ear branch (`earOFinal` /
  `earOFoldFrom`) at `run2d_refines`.
- `sF.ro = s.ro` at `run2d_refines`.
- `PolyMemCtx` / `Run2dCtx` bundling; `getFunc` sanity theorems for all
  program ids on the verified path.
- `polyTopFunc` block 6 runs `run2dTopFunc` (the former n>=5 stub is gone).

## Open gaps

### GAP 7 — no differential (objdiff) coverage of the executed ear/tess loop
Severity: fidelity gap (the last substantive one).

`formal/tools/objdiff.sh` diffs only the OBJ *parse* model
(`formal/ObjDiff.lean` vs `tests/obj_dump.c`). `formal/tools/c2flat.py` emits
FlatC for only `tobj_tess_result_init_f/_d` (its `FUNCS` list). The executed
ear-clipping loop that GAP 4 formalizes — `earMemLoopFunc`, `epsScaleFunc`
(`formal/Obj/C0/EarMemStep.lean`) — is hand-written FlatC with **no**
differential check against `tobj_tess.c`, so a transcription error in it would
not be caught by the C/Lean diff harness.

Progress: `formal/tools/epsdiff.sh` now runs the actual FlatC `epsScaleFunc`
through the executable interpreter (`formal/EpsScaleDump.lean`,
`Obj/CExec.lean`) and diffs it against the C expression
(`tests/eps_scale_dump.c`) over a sweep of `eps_bits x relax` inputs (0, 1, 2,
3), including 0 / subnormals / -0 / negatives / NaN / +-inf / near-DBL_MAX.
52 vectors match. This covers the `eps_scaled` sub-computation; the relax-0
`eps * 1.0` vs `eps` difference is not observable (NaN * 1.0 keeps the same
bits). Wired into `check.sh`.

Still open: the clip / guard / relax-escalation *control flow* of
`earMemLoopFunc` (and `tobj_tess_run2d`) is not yet differentially checked.

Suggested next step: extend `c2flat.py` to translate `tobj_tess_run2d` (and
the eps / scale helpers it depends on) and diff the emitted program against the
Lean `run2d*` definitions — or drive `earMemLoopFunc` through the same
interpreter harness with a C-transcribed script and diff the emitted
triangle/status stream.

### GAP 3 — n3/n4 wired branches drop their postconditions
Status: **CLOSED** (commit `0d0f824`). `n3_full_call`, `n4_full_call` and the
two wired branch theorems now expose concrete output-block witnesses for
`ob`/`kb`/`rb` instead of `!= none` or bare existence.

- `formal/Obj/C0/N3Callable.lean:38` — `n3_full_call` reduces the precise
  `ob`/`kb`/`rb` facts of `n3_full_refines` to `!= none`.
- `formal/Obj/C0/N4Callable.lean:52` — `n4_full_call` does the same.
- `formal/Obj/C0/PolyN3Wire.lean:118` — `poly_n3wire_branch` concludes only
  `exists sF, BlockRunsCall ... sF`, discarding the `!= none` facts it proves
  at line 120.
- `formal/Obj/C0/PolyN4Wire.lean:116` — `poly_n4wire_branch` likewise (facts
  at line 128).

C emits one triangle plus status for n==3 and two triangles plus status for
n==4; none of that reaches the wired boundary. Suggested fix: carry the exact
`ob`/`kb`/`rb` facts through the callable summaries and the wired branch
theorems.

### GAP 4 — the executed ear loop omits C's clip decision and guard logic
Status: **CLOSED**. The executed loop now derives its clip /
rotate decisions from the state (`autoScript`), threads the reflex update
through the advancing fold, and is proved terminating for every `5 <= n <=
2^31` (`run2d_wired_total`, no script or termination hypothesis). The wired
program is `polyTopWProg = run2dWiredProg ++ #[polyTopWFunc]`, and
`poly_top_total_ge5` composes the `n` dispatch with `run2d_wired_total`.
`PolyTopWAll.lean` extends that to a single `poly_top_total` over all `n`
(`n < 3`, `n = 3`, `n = 4`, `5 <= n <= 2^31`) on `polyTopWProgAll`, with the
non-vacuity witness `cw_poly_top_total_entry` (`PolyCtxAllWWitness.lean`).
GAP 5's unified-capstone step is therefore also closed.

Severity: significant fidelity gap, but not an uncovered branch of the C0
program (those branches simply do not exist in it).

- `formal/Obj/C0/EarMemStep.lean:27` — `earMemLoopFunc` only calls
  `fid_memIter`, decrements `remaining`, and jumps. The called
  `earOneIterFunc` -> `earClipStepFunc` unconditionally emits and relinks.
- `tobj_tess.c:204-300` additionally performs ring/reflex initialization,
  `orient2d`/`point_in_tri` clip decisions, guard escalation, relaxation, and
  a forced-clip backstop.
- Proved but not wired into the canonical program: `EarRing`,
  `EarFlatDecision`, `EarGuardFlat`, `EarGuardCounter`, `EarLoopGuard`,
  `EarGuard`, `EarDecision`, `Run2dDispatch`.

Progress: the guard/relax counter chain is now **executed** by
`earMemLoopFunc`'s guard block (`EarMemStep.lean`), using guard-state registers
60-63 and temporaries 30-37. `EarGuardCanon.lean` proves the composed guard
(`RunsCall.append_normal` of `ear_guard_counter_run` and the old branch), and
`ear_mem_loop` / `run2d_refines` thread the new register facts. The chain's
result is moved into the relax register 63 (`.mov 63 37`), and the guard
theorems expose its updated value; so the guard state now actually evolves.
No new function ids were introduced. The guard chain drives the branch to
the geometry/decision blocks. The label-1 block now executes the geometric decision instructions
(`ear_mem_decision_step`): it calls `dabs`, computes `wind*raw`, the degenerate
and convex comparison bits, forms `clipBits`, writes the clip bit to register
38, and branches to the clip body (label 3). The decision inputs are now data-driven from registers 65-68 threaded through
`Run2dCtx`, `run2d_refines` and the fold. `ear_mem_loop` now takes arbitrary
decision inputs (`raw`/`wind`/`eps`/`blocked` plus comparison bits) and uses the
proved `ear_mem_decision_step_general` at every step; `ear_clip_eq_clipDecision`
connects the executed clip bit to the pure decision. The values passed at
`run2d_refines` are still the degenerate case `raw = wind = eps = 0`,
`blocked = 0`, for which the decision provably clips, preserving the fold's
progress invariant. A genuine no-clip body (label 4:
advance `cur` to the stored next vertex, load the following vertex from `N`,
increment guard, no emit) is now in `earMemLoopFunc` with
`ear_mem_no_clip_step` proving its refinement, and `noClip_then_clip_bounded`
supplies the termination budget. `ear_mem_loop` is also parameterised by the
guard register value so a no-clip iteration can be followed by further loop
steps. At the abstract level,
`clip_loop_terminates_any` (`EarProgress.lean`) now proves termination for an
arbitrary clip decision (clip, guard advance, relax escalation, backstop) using
the lexicographic `(remaining, budget)` measure, together with invariant
preservation for `rlx ≤ 2` and `grd ≤ rem + 1` and `Ear.iterate_add`. The main fold still takes only the clip path
because the threaded decision inputs are degenerate. The full `point_in_tri` blocked scan
and non-degenerate geometry are not modeled, so the loop remains an always-clip
refinement of C. As a prerequisite for a no-clip body path,
`noClip_then_clip_bounded` (`EarProgress.lean`) proves that with a bounded
guard/relax state, non-clipping iterations force a clip within a computable
budget.
`ear_guard_counter_matches_guardBits` (`EarGuardCounterRun.lean`) connects the
executed chain's outputs to the pure C guard model `guardBits` /
`guardOutcome` in `EarGuard.lean`. `ear_orient2d_call` (`EarMemStep.lean`)
provides a callable `orient2d` in the canonical program, and
`ear_p2d_point_call` (`EarMemStep.lean`) does the same for the p2d point loader,
registered as `fid_p2dPointCanon`. `ear_geometry_step` (`EarGeometryBlock.lean`)
moreover proves that a dedicated loop block can load the three p2d points, call
`orient2d`, and write the raw value into register 65 while saving/restoring the
pointer registers. That block is now on the executed path: the guard branch selects label 5, and
`ear_mem_loop` composes guard, geometry, decision, and clip body each iteration.
Memory preservation for the p2d block across clip bodies is now exposed by the
body-refinement theorems;
`EarDecision.lean` connects the pure `clipDecision` bit to `Ear.step`'s
`decide` predicate. Both `orient2dFunc` and `earFlatDecisionFunc` are now
registered in the canonical `earMemLoopProg` with `getFunc` sanity theorems
(`fid_earOrient2d_correct`, `fid_earFlatDecisionCanon_correct`), so the
geometric decision is executable in the canonical program, and the geometry
block is called on every loop iteration. The remaining fidelity gap is that
the fold still assumes a clipping decision (`raw = wind = eps = blocked = 0`):
`ear_mem_iter_noclip` (`EarNoClipFold.lean`) proves that a full guard → geometry
→ no-clip-decision → no-clip-body iteration is executable and advances `cur`
to the stored next vertex while loading the following vertex; composing that
result with a subsequent clip fold is proved by `ear_mem_loop_with_noclip`
(`EarNoClipFold.lean`), which composes guard → geometry → no-clip decision →
no-clip body → clip-only fold with the evolved `(prev, cur, next)` triple.
`ear_mem_loop_dual` (`EarDualFold.lean`) bundles both outcomes with a
parameterised final `(cur, next, next2)` output spec. `run2d_refines` now calls `ear_mem_loop_dual` (with `Run2dCtx`/`PolyMemCtx`
extended by the no-clip case's geometry and bound hypotheses), so the executed
top-level path goes through the dual-outcome fold. The concrete instance still
selects the clipping branch; a non-degenerate p2d instance selecting the
no-clip branch is proved by `ear_mem_loop_with_noclip` but is not yet
instantiated at the C entry point.

Suggested fix: extend `earMemLoopFunc` with the decision/guard instructions and
prove each new block, then re-run the fold with the wider body.

### GAP 5 — polyTopFunc n3/n4 branches are stubs
Status: **CLOSED**. `PolyTopWAll.lean` defines `poly_top_total`, a single entry
theorem over `PolyCtxAllW` / `polyTopWProgAll` covering `n < 3`, `n = 3`,
`n = 4`, and `5 <= n <= 2^31`. The n = 3 branch yields exactly
`n3OutO`/`n3OutK`/`n3OutR` and the n = 4 branch exactly
`n4OutO`/`n4OutK`/`n4OutR` (no more `sF.mem = s.mem` stub), wired through the
shifted `fid_n3W`/`fid_n4W` callables appended to the wired `run2d` program.
Non-vacuity: `cw_poly_top_total_entry` (`PolyCtxAllWWitness.lean`). The earlier
`polyTopUFunc` / `unifiedProg` line of work (`PolyUnified.lean`) is retained as
the shape that motivated the append-and-shift construction.

Severity: moderate; same class as the n>=5 stub that was already fixed.

- `formal/Obj/C0/PolyTop.lean` blocks 3 and 5 are `[.ret none]`, so
  `poly_top_refines` claims `sF.mem = s.mem` and `b = 3` / `b = 4` while C
  emits triangles and status.
- The real calls live in separate programs: `polyTopN3WireFunc`
  (`formal/Obj/C0/PolyN3Wire.lean`) and `polyTopN4WireFunc`
  (`formal/Obj/C0/PolyN4Wire.lean`), not connected to `polyTopProg`.

**Structural blocker:** the n3/n4 functions cannot simply be appended to
`polyTopProg`. Their internal fids point into their own base programs — e.g.
`fid_scale6_full := prog.size + 1 = 14` (`N3Full.lean:23`), which in
`polyTopProg` is `earClipStepFunc` — so any concatenation silently misroutes
calls. Closing this gap requires a unified program with *renumbered* fids for
every branch function, plus updating all call sites and proofs that mention
those fids. That is a much larger refactor than the n>=5 fix.

Progress: `PolyUnified.lean` defines a `unifiedProg` that holds the n4 chain,
a renumbered n3 chain (`n3FullFuncU`), and the run2d/dispatch layer, together
with `getFunc_append_shift` / `getFunc_append_left` helpers and sanity theorems
for all four unified fids and for the two shifted internal n3 fids
(`fid_orient2dU_correct`, `fid_scale6U_correct`). `scale6FuncU` now carries the
shifted `flatFmax` fid, and `blockRunsCall_prog_to_unified` transfers base-program
body proofs into `unifiedProg`; `orient2d_full_call_summaryU`, `flatFmax_call_summaryU` and
`scale6_call_summaryU` are re-proved there (with `stepCall_weaken_prog_to_unified`
and `blockRunsCall_prog_to_unified` transfer helpers). The full call-summary
chain is now re-proved in `unifiedProg`: `n3_compute_prefix_refinesU`,
`n3_setup_refinesU`, `n3_full_refinesU`, `n3_full_callU` (exact emitted `ob`/`kb`
blocks and status write), `n4_full_callU`, plus the unified dispatch lemmas.
`polyTopUFunc` blocks 3/5 invoke `fid_n4Callable` / `fid_n3CallableU`;
`poly_top_3U`, `poly_top_4U` and `poly_top_unified_small` prove those branches
with output/status witnesses. (The stub branches were superseded by
`PolyTopWAll.lean`'s `poly_top_total`; see the GAP 5 status above.)

### GAP 6 — projection components are not composed
Status: **CLOSED**. `ProjUnified.lean` defines `projUnifiedProg` (= `bboxProg3`)
and proves `project_refines`: a single theorem composing the span call
(`span_call_summaryU`), the drop call (`drop_call_summaryU`) and the fallback
loop (`fb_loop_refinesU`) over one program, concluding the projected
`fbFold` write. `proj_program_contains_all` records that the three stages live
in one program. Imported by `formal/Obj.lean`.

Severity: integration gap.

- `span_call_summary`, `drop_call_summary` (`BBoxFallback2.lean`) and
  `fb_loop_refines` (`FallbackLoop.lean`) are proved in separate programs.
  `bboxProg` (with `bboxLoop`) and `bboxProg2`/`bboxProg3` (with drop and
  fallback) have no single containing program and no composition theorem.

**Structural blocker:** as with GAP 5, `bboxProg` and `bboxProg2/3` have their
own fid layouts; a single program requires renumbering their internal calls.

Suggested fix: define one projection program containing all three stages and
prove a single `project_refines` that composes them.

### RESOLVED — Ear.clipCount undercounts backstop clips
`Ear.clipCount` increments only when `decide e = true`, but C also clips at
relax level 2. The corrected model `Ear.realClipCount` / `Ear.emitted`
(`EarProgress.lean`) counts both. `realClipCount_at_termination` proves
`Ear.realClipCount decide e k = e.rem - 3` for any terminating decision path,
so a clip-count-indexed fold now has a sound count model.

## Cosmetic (not tracked as gaps)

- Several component lemmas are unused outside their own files; this is expected
  for a library of refinements.
- The `fid_*_correct` sanity theorems are intentionally unused by proofs: they
  exist to lock program indices against future refactors.
