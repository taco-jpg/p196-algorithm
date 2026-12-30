# N76WidthFourExclusion — original width-four seam exclusion

**Label: LEAN-VERIFIED.** No initial seam of length 4 can satisfy the first
seven original accepted transitions of the decimal rec0/U20/V3 N76 fixture,
with displacement 10 and its original moving trims. Therefore the complete
width-four case of the published first-76 acceptance criterion is excluded.
Other widths and the decimal existence conjecture remain unresolved.

## Exact physical statements

The principal endpoint is `N76Construction.WidthFour.width_four_seven_steps_impossible`:

```lean
theorem width_four_seven_steps_impossible (Q : Nat → List Nat)
    (hw : (Q 0).length = 4)
    (hE : ∀ t, t < 7 →
      mwedgeOK 10 (localEdge t (Q t) (Q (t + 1))) = true) : False
```

Here `localEdge` is the existing `N76CycleLift.localEdge`, built from the
original `N76AssemblyMod11` pieces and trims. The seven source phases are
0 through 6. The theorem assumes no coefficient domain, independent carry,
later seam width, projected-model equation, modular filter, or cycle closure.
The original accepted edge at phase 0 supplies the coefficient bound 18;
the published width-preservation theorem supplies every later width.

The cyclic corollary is `N76Construction.WidthFour.no_first76_width_four`:

```lean
theorem no_first76_width_four (Q : Nat → List Nat)
    (hw : (Q 0).length = 4)
    (hE : ∀ t, t < 76 →
      mwedgeOK 10 (N76AssemblyMod11.edge Q t) = true) : False
```

The corollary uses only the first seven of those assumptions. Their source
and target indices are strictly below 76, so the existing modulo indexing
reduces to the original local transitions without a wraparound assumption.
The endpoint does not supply a decimal seed or an accepted returning family.

## Execution matches the complete original edge

The package imports the existing
[`N76DeterministicSuccessor`](../deterministic-successor.md) proof. It does not
copy `WidthControl` or `NextSeam`. That proof identifies an accepted edge with
all actual source/border/window guards and the unique extracted successor.

`WidthFourFrames` checks all 76 literal records against the original fixed
phase definitions. Each record contains both physical inlets, the middle
movement, both cases of the boundary words and prefix/suffix matches, and the
fixed left/right target windows. `frames_checked` proves the entire literal
table equal to these definitions; `frames_length` proves its length is 76.

`WidthFourExecution` normalizes the source seam in its actual low direction
and the reversed source in its actual high direction. The outgoing carries
select the corresponding fixed fields. Their binary bounds follow from the
source bound; they are never chosen independently. The middle retains the
extra coefficient caused by growth alignment. Acceptance checks both full
outer matches and both discarded middle boundaries before returning the crop.

`successor_iff` proves, for every phase below 76, that the stored-frame
successor returns `some Z` exactly when the source has length 4 and the
original edge to `Z` is accepted. `seven_steps_execute` derives that seven
actual accepted transitions produce `some (Q 7)`. These are functional Lean
proofs, so the final theorem does not trust the separate numerical program.

## Complete finite coverage

Actual phase-0 acceptance bounds each of the four initial natural
coefficients by 18. Thus the initial space consists of all 130321 ordered
lists in `{0,...,18}^4`, including zero entries. No symmetry reduction,
positivity restriction, or guessed carry state removes a case.

Each public `block00` through `block18` fixes the first coefficient and
quantifies all three remaining coefficients as `Fin 19`. The final
`all_seeds_rejected` proof exhausts a 19-way bounded disjunction with
`omega` and `rcases`.
The retained proof layouts are:

| First coefficient | Literal finite checks | Cases in those checks | Cases discharged by the tail theorem |
|---|---:|---:|---:|
| 0 | One `Fin 19` cubed check | 6859 | 0 |
| 1 through 3 | 19 `Fin 19` squared checks per block | 20577 | 0 |
| 4 through 18 | Two `Fin 19` squared checks per block | 10830 | 92055 |
| Total | 88 checks | 38266 | 92055 |

Every literal finite check uses `decide +kernel`. The analytic complement
and the literal checks together cover all 130321 initial lists. In every
case `execute 0 7` is `none`. The actual-path proof would instead return
`some (Q 7)`, which gives the final contradiction.

## Prior tail result and exact boundary bridge

The terminal classification is existing work, supplied by
[`V3JunctionTail.tail_constraint`](../../../../lean/P196/MovingWallRegeneration/JunctionTail/Ports.lean).
At a phase divisible by 6, its full raw-splice premise forces the final
source coefficient to be 4 or 13. The related
[`V3JunctionTail.TailDynamics`](../../../../lean/P196/MovingWallRegeneration/JunctionTail/TailDynamics.lean)
module proves subsequent terminal updates and the conditional
`phase0_penultimate` restriction. Both are part of the earlier
[`V3JunctionTail`](../../../bands/three-cell-junctions/right-boundary-dynamics.md) result, published in commit
`c61f9b6e4ccfe02d2b098889b5f9bf8ea3cd519f`.

The new `WidthFourTailBridge` imports `Ports` and proves the required
identification for this fixture at phase 0: both moving paddings are empty,
both original trims are 1, and the original accepted edge supplies the exact
complete raw-splice equality and source bounds. The public tail theorem then
rejects every terminal other than 4 or 13. It is not applied to an unmatched
stationary edge or an independently selected carry. No additional
penultimate restriction from `TailDynamics` is needed or assumed here.

The first four completed blocks were preserved. The remaining fifteen use
this imported classification to reduce the size of their kernel computations,
without changing their quantified block statements or excluding extra cases.

## Discovery, verification and retained history

One numerical trial inspected all 130321 initial lists once. Its saved
phase-0-through-6 rejection counts were
`[116603,10616,2618,322,130,0,32]`; no candidate reached closure. That trial
motivated the proof and was not rerun. These numerical observations are
discovery provenance; the physical theorem follows entirely from the Lean
execution proof, finite cases and imported tail theorem.

All 23 original modules compiled and independently replayed with the official
Lean 4.19.0 `lean4checker`. All 30 registered endpoints were printed for an
axiom audit. They use only `propext` and `Quot.sound`, with no custom axioms,
`sorry`, `admit`, or `native_decide`. The two frame endpoints and `block00`
are axiom-free; blocks 1 through 3 use `propext`, and the remaining proof
endpoints use the listed standard axioms.

Each invocation used one CPU, an 8 GiB address-space cap, and 1200-second
CPU/wall caps. The maximum observed peak RSS was 6060848 KiB; the longest
successful individual invocation took 116.755 seconds. Aggregate successful
build/replay CPU time was 888.153 seconds. Independent semantic review
checked all source-matching receipts, all 76 frame records, all 19 case
blocks, the actual tail bridge, and the final physical theorem. No query or
build was repeated by the reviewer.

The private verification record preserves the first execution proof's
simplifier-order repair, the first tail-bridge attempt with a missing
dependency object, and the dependency import-path repair. A wrapper's exit
75 deliberately paused before dispatching block 4; it was not a failed
Lean execution. Earlier uncompiled block layouts and every completed receipt
remain preserved. Only source-matching successful receipts are counted.

The public candidate changes import lines only. Namespace, definitions,
theorem statements and proof bodies are byte-identical to the independently
reviewed private sources. It imports the already-public deterministic
successor and tail theorem. The unchanged repository gate
`python3 tools/verify.py --changed 835cf35530bf89ca5d82bab49e31f08c78c6a008`
passed on the public paths: all 23 modules built, all 23 independently
replayed, and all 30 endpoints passed the axiom audit. The full gate took
1077.508 seconds with a peak child RSS of 6240072 KiB under the recorded
one-CPU/8-GiB limits. Source and registry hashes matched before and after
verification. Report-only updates record that completed gate.

## Files and remaining scope

The root is
[`WidthFourExclusion.lean`](../../../../lean/P196/SeamPeriod76/WidthFourExclusion/WidthFourExclusion.lean),
with the 23-module closure registered in
[`N76WidthFourExclusion.json`](../../../../lean/registry.d/N76WidthFourExclusion.json).
The registry exposes all 30 public proof endpoints. Repository verification
uses `python3 tools/verify.py`; the publication gate checks the changed closure.

This decides only the exact original N76 phase-0 width-four family. No
claim is made about other widths, different alignments, different background
rotations, unrestricted N76 existence, decimal Lychrel existence, or the
orbit of 196. The construction still requires an actual returning family
outside this excluded case.
