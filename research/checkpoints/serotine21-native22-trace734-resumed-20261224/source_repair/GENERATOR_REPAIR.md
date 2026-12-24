# Trace734 repair01 generator contract

Status: `SOURCE_ONLY_UNCOMPILED_PENDING_ACTUAL_REPAIRED_GATE`.

The original generator is identified by SHA256 `fa581e02b36930f80af8292a4e5b7d96392203b8227bed8ce44951759c94ae4e` in the actual failed run's `candidate_manifest.json`. Its complete text was unavailable locally during this repair; no original generator was modified. `repair_source.py` is the supplied deterministic transformation of the exact failed source, SHA256 `430dd03685808ef327e9a62d6e67a2902cbc57769ed1e3eaf117a71772f8f771`. It writes only the separate repair candidate, diff, 和 report.

The original source emitter requires precisely these two corrections.

## 1. Type the64 clause-decoder matches explicitly

For each existing `traceClause<ID>` definition with `19528 <= ID <= 19591`, retain its original block, offset, clause decoder, 和 empty fallback. Emit:

```lean
def traceClause19528 : CNF.Clause Nat :=
  match (traceBlock000[130]? : Option Std.Tactic.BVDecide.LRAT.IntAction) with
  | some (Std.Tactic.BVDecide.LRAT.Action.addRup _ c _) => c.toList.map (fun l => (l.natAbs - 1, decide (0 < l)))
  | _ => []
```

The example retains the original `19528` coordinates. The full original mapping is recorded under `affected_definitions` in `repair_report.json`: IDs19528 through19590 use `traceBlock000` offsets130 through254 in steps of2; ID19591 uses `traceBlock001[0]?`. No coordinate calculation is changed.

The accepted `TraceParts.Part000` source declares the blocks as `List Std.Tactic.BVDecide.LRAT.IntAction` (saved exact source, SHA256 `7ea56d2d59af94acd38981f4465826ecb1b881628e0536d1ae81bbd7047415fa`, declarations at lines11 和270). The official Lean4.19 source defines `IntAction := Action (Array Int) Nat` 和 `Action.addRup (id : Nat) (c : beta) (rupHints : Array Nat)`; the exact original declaration uses the Greek identifier, retained in `evidence/StdLRATActions.lean.txt`, lines22–24 和41. Thus `c` is the unchanged `Array Int` payload. This repair adds no cast, new decoder, or changed sign convention.

Leave the existing `.addRup` expressions in `traceAction<ID>_binding` theorem statements unchanged. Leave every theorem header 和 proof body unchanged, including the later `unfold`, `rw [traceAction<ID>_binding]`, 和 `rfl` steps.

## 2. Use an ordinary comment before the namespace-opening command

Replace only the opening marker of this exact comment:

```lean
/- Existing two accepted prior-hint ranges restricted to the same owned interval. -/
open SavedTraceAssembly SavedHintOrder
```

The failed source used `/--` before `open`, which the actual compiler rejected as an unattached documentation comment. All comment text 和 the following command remain unchanged.

## Exact regeneration checks

`repair_source.py` verifies the original source hash before transformation. It requires exactly64 matching definitions in their original ID order 和 exactly one matching comment. Its exact inverse must recover every original byte. It additionally compares all734 complete theorem headers 和 proof bodies, all numeric tokens, all6 direct imports, all734 axiom-print names in order, 和 both aggregate bounds `65 <= j.val` / `j.val < 129` at type `Fin 11649`.

The resulting source is625861 bytes, SHA256 `03af4f1ee39a41dfc309c9069df7563af035829800da4d4887ddae794d2a791d`, Git blob `1d8c61ad1197e8f1995cce14338836efbb4890db`. No source-producing program in this directory invokes Lean, a checker, a solver, or a workflow. The unchanged99 accepted import map remains SHA256 `5d8a69084855299556edf0ccddabdd379fcc2a8bef7a04d4bf931ff32a7a57f3`.
