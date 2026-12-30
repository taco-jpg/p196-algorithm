# Reset caps for the original 76-phase physical interface

**LEAN-VERIFIED:** five modules / 14 audited endpoints. Independent source/candidate semantic reviews and the unchanged public build, official kernel replay, and axiom gate passed.

For every canonical phase `t : Fin 76`, explicit two-coefficient caps on each end of an arbitrary bounded middle word give a source whose deterministic successor passes the original physical edge checker. [CapAcceptance](../../../lean/P196/Boundaries/Seam76/ResetCaps/CapAcceptance.lean) constructs an actual accepted edge at each phase. The separate [PhaseSix](../../../lean/P196/Boundaries/Seam76/ResetCaps/PhaseSix.lean) calculation shows that these particular cap choices do not themselves form a successor-closed family.

## An arbitrary middle with four controlled coefficients

The source word is

```lean
cappedWord h b z M = [h, 18 * b] ++ (M ++ [0, z])
```

The middle `M` is any finite list with every coefficient at most18. It is not restricted to a previous fixed separator or to a finite middle-word census. The `headCap` and `tailCap` definitions in `CapData` provide the phase-specific values `h`, `b`, and `z`. Their checked ranges are `h ≤ 18`, `b ≤ 1`, and `z ≤ 8`.

`cap_facts` checks those explicit choices against the existing76 frame records. It includes the actual inlet bounds, physical prefix/suffix conditions, padding alignment, and the target borders to be discarded. It imports the previous frame table and its original-checker connection; it does not recalculate the old frame projections.

The public result identifier is `N76ResetCaps`. The private namespace `N228GuardedCaps` is deliberately preserved by import-only relocation. The theorem does not assume an accepted N228 seam merely because that namespace was used during development.

## The carries are actual normalization carries

`capped_low_norm` gives the complete normalization of the source with an actual binary low inlet. The first two coefficients reset the carry entering `M` to `b`. The final `[0,z]` resets the whole-word low exit to0, while retaining the real normalization result and real exit carry of `M` in the produced word.

`capped_high_norm` gives the corresponding normalization from the other end. When `z + r < 10`, the reversed cap `[z,0]` resets the carry entering `M.reverse` to0. The far-end `[18*b,h]` gives the whole high exit `(h+b)/10`. The middle's carry remains the result of the actual normalization; it is not an independently chosen variable.

Both statements reuse the existing `norm_append` and bounded-carry theorem. The caps provide sufficient endpoint conditions for arbitrary bounded middles.

## Both borders of the complete physical window

`capped_window_shape` expresses the complete frame window as

```lean
firstValue f h b :: (W ++ [lastValue f z])
```

with `W.length = M.length + 3`. The proof retains the real low and reversed high normalizations inside `W`. It handles both permitted alignments of the high-side padding.

`capped_window_guards` proves that taking the left discarded portion and dropping the retained seam portion give the exact required target borders. This accounts for both ends of the complete window along with the actual carry conditions.

`capped_original_guards` then identifies that frame window with the original `middleWindow`, uses the actual low exit0 and high exit `(h+b)/10`, and proves the original `seamGuards`. `capped_original_accepted` applies the established `guarded_next_accepted` theorem after those guards have been discharged. Its general statement applies to `t < 456` with `CapFacts (actualFrame t) h b z`.

The explicit finite family uses `frames_checked` to supply that actual-frame premise at every canonical phase. The main endpoint is

```lean
phaseWord_accepted (t : Fin 76) (M : List Nat)
  (hM : ∀ v ∈ M, v ≤ 18) :
  mwedgeOK 10 (localEdge t.val (phaseWord t.val M)
    (nextSeam t.val (phaseWord t.val M))) = true
```

When `M.length = 14`, `phaseWord_width18` proves that both source and deterministic target have length18. It does not claim that the target has the prescribed caps for the next phase.

## The literal phase6→7 choices fail to connect

The companion `PhaseSix` module computes one necessary compatibility fact without choosing a free carry or assuming an accepted transition. For every bounded `M`, with no length assumption,

```lean
(nextSeam 6 (cappedWord 0 0 4 M)).headD 0 = 1
```

The proposed literal phase7 cap `cappedWord 8 1 0 N` starts with8, for arbitrary `N`. Therefore

```lean
nextSeam 6 (cappedWord 0 0 4 M) ≠ cappedWord 8 1 0 N
```

`phase6_to7_original_impossible` transfers the same mismatch to the unchanged original edge checker using `accepted_iff_nextSeam`. No bound or length premise is imposed on the target middle `N`.

This excludes only that literal cap transition. Other caps, larger families of endpoint states, arbitrary accepted seams, and ordinary decimal trajectories remain outside this exclusion. The positive one-step construction remains valid.

## Modules, prior work, and verification

| Module | Audited endpoints | Role |
|---|---:|---|
| `CapData` | 1 | Explicit caps checked against the existing76 frames |
| `CapNorm` | 4 | Word length/bounds and exact low/high normalization |
| `CapWindow` | 2 | Complete physical window and both discarded borders |
| `CapAcceptance` | 4 | Original guards, actual accepted edges, and width18 |
| `PhaseSix` | 3 | Actual successor head and literal phase6→7 obstruction |

The package reuses the published `N76WidthFourExclusion.WidthFourFrames`, `N76WidthFourExclusion.WidthFourExecution`, and `N76DeterministicSuccessor.NextSeam` interfaces. It does not copy old physical calculations, separate LEFT6/RIGHT5 controls, or prior fixed separator constructions. The new contribution is the sufficient four-coefficient reset pattern with an arbitrary bounded middle, its full original-checker acceptance proof, and the exact failure of these literal choices to connect at phase6→7.

The four-module core and separate companion passed source-matched Lean4.19.0 compilation and official `lean4checker` replay under one-CPU,8GiB,1200-second limits. The successful checks used9.996768 seconds wall and 9.815466 seconds CPU in aggregate, with peak RSS522632KiB. The finite `cap_facts` certificate is axiom-free. Across all14 endpoints, the only axioms used are standard `propext` and `Quot.sound` where needed. Seven earlier failed elaboration attempts remain as private provenance; none is counted as a verified source.

Public packaging preserves every source body and namespace, relocating only imports of the new private modules. The registry uses two roots, `CapAcceptance` and `PhaseSix`, whose combined closure is exactly these five modules. The independent semantic review and unchanged public gate remain separate checks.

No numerical input was changed or queried for this package. It supplies neither a jointly compatible228-seam assignment nor a closed accepted cycle. No decimal Lychrel witness, equality with an iterate of196, or decision of the196 conjecture is asserted.

The unchanged `python3 tools/verify.py --changed 7443d43c55836fbe95dfd3e87088e6199793b4aa` gate passed all five public builds, five fresh official kernel replays, and 14 endpoint audits in50.779175 seconds wall time,50.068957 CPU seconds, with538560 KiB peak child memory. Source and registry bytes remain identical to the reviewed candidate; concurrent V3RefillDomain was preserved.
