# Five original edges and the exact limit of the middle-ending1 family

**LEAN-VERIFIED:** 4 new modules /11 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

The refined source `repairedSource (P ++ [0])` gives five consecutive original physical edges at phases6–10 for every bounded finiteP. WhenP has length13, all six seam words have width18. Its exact phase7 middle has the form `K = A ++ [1]`. For that family, the resulting next word cannot pass the original phase11 checker for any target.

The positive construction is in [FiveEdges](../../../lean/P196/Boundaries/Seam76/FiveEdgeLimit/FiveEdges.lean). The matching limitation is in [MidOneBarrier](../../../lean/P196/Boundaries/Seam76/FiveEdgeLimit/MidOneBarrier.lean), using the same full-word functions and actual normalization carries. No claim about arbitrary N228 seams or all possible cap families follows.

## A sufficient actual phase10 source

[PhaseTen](../../../lean/P196/Boundaries/Seam76/FiveEdgeLimit/PhaseTen.lean) proves that every bounded source `C ++ [4]` passes the original phase10 checker with its explicit output `tailFourOut C`.

The complete physical window is `tailFourOut C ++ [5]`. Its low exit is0. The high exit is the actual carry from the reversed normalization ofC; both binary possibilities satisfy the prefix condition. The final5 supplies the required discarded right border.

The same module tracks the earlier construction when its phase7 middle ends in1. For boundedA, define

```lean
Q := oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1])))
```

`mid1_phase10_suffix` proves `Q = C ++ [4]` for a boundedC. `phase10_after_mid1` therefore proves the original phase10 acceptance fromQ to its actual `nextSeam 10 Q`. The conclusion uses the complete earlier phase9 output, not an independently chosen word with the desired suffix.

## The required middle-ending1 form is actually attained

The four-edge [N76TailFiveChain](terminal-five-four-edge-chain.md) theorem applies to `repairedSource M`. Here the free middle is specialized to `M = P ++ [0]`, so the initial word is

```lean
repairedSource (P ++ [0]) = [7,18] ++ (P ++ [0,1,4])
```

`phase6_zero_tail_bridge` constructs a boundedA with `A.length = P.length + 1`. It computes the full actual phase6 window as

```lean
[8,16] ++ (A ++ [1,5,5])
```

Comparing this with the already accepted complete phase6 target identifies its middle exactly as `A ++ [1]`. Thus the actual first successor is `incomingTail 16 5 (A ++ [1])`. The needed middle shape is derived from the original transition; it is not an additional existence assumption.

`five_original_edges` then supplies these five connected checks:

| Phase | Source | Target |
|---|---|---|
| 6 | `repairedSource (P ++ [0])` | `incomingTail 16 5 (A ++ [1])` |
| 7 | That complete incoming word | `tailOut 16 5 (A ++ [1])` |
| 8 | That complete phase7 output | `tailTenOut (tailOutCore 16 5 (A ++ [1]))` |
| 9 | That complete phase8 output | `Q` |
| 10 | `Q` | `nextSeam 10 Q` |

All five statements use the unchanged original `mwedgeOK 10 (localEdge ...)` checker. `five_edges_width18` proves all six seam lengths are18 when `P.length = 13`, using the original accepted-edge width equality.

## The preceding coefficient fixes the limit

Knowing only thatQ ends in4 is sufficient for phase10 acceptance. [MidOneBarrier](../../../lean/P196/Boundaries/Seam76/FiveEdgeLimit/MidOneBarrier.lean) strengthens the endpoint information to

```lean
Q = D ++ [x,4]
```

with boundedD and `6 ≤ x ≤ 9`. These values come from the actual normalization of `A ++ [1]`; no carry is selected independently.

[PhaseElevenBarrier](../../../lean/P196/Boundaries/Seam76/FiveEdgeLimit/PhaseElevenBarrier.lean) proves that an actual phase10 successor of any such source ends in a coefficient between10 and 14. More precisely, with `c = (norm 10 D 0).2`, its last coefficient is

```lean
4 + (x + c) / 10 + x
```

The original phase11 checker cannot accept any source ending in a coefficient at least10. The theorem derives the required source bounds from assumed acceptance itself. Its actual low exit becomes1, making the final window coefficient11, whereas the required right border is10. This contradiction applies to every target word.

The final endpoint states the scoped consequence directly:

```lean
mid1_phase11_impossible (A Z : List Nat)
  (hA : ∀ x ∈ A, x ≤ 18) :
  let Q := oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1])))
  mwedgeOK 10 (localEdge 11 (nextSeam 10 Q) Z) ≠ true
```

The five accepted transitions remain valid. This exact `K = A ++ [1]` refinement cannot supply a sixth accepted transition at phase11, regardless of the chosen target. Other middle forms and cap choices are not excluded.

## Attribution, source preservation, and verification

| New module | Audited endpoints | Role |
|---|---:|---|
| `PhaseTen` | 3 | Sufficient phase10 source and attained terminal4 |
| `PhaseElevenBarrier` | 3 | Actual high terminal coefficient and phase11 rejection |
| `MidOneBarrier` | 2 | Exact preceding coefficient for the middle-ending1 family |
| `FiveEdges` | 3 | Attained phase7 middle, five connected checks, and six widths18 |

The package imports the earlier `N76TailFiveChain` interfaces. It reuses original frames, normalization bounds, deterministic acceptance, and accepted-edge width equality. `MidOneBarrier` strengthens the preceding-coefficient information from the frozen `PhaseTen` suffix arithmetic. Its private `pair_bound` and `tail10_pair` helper proofs are inherited verbatim and carry no separate novelty claim.

All four final sources passed Lean4.19.0 compilation and official `lean4checker` replay. Successful checks used9.598182 seconds wall and 9.225092 seconds CPU in aggregate, with peak RSS467956KiB under the established one-CPU/8GiB/1200-second limits. The11 endpoint audits use only standard `propext` and `Quot.sound` where needed. The failed first FiveEdges elaboration is retained; its successful second source is the one packaged.

Every source body and namespace is preserved. Only imports are relocated. Two registry roots, `FiveEdges` and `MidOneBarrier`, give exact closure of the four new modules without adding an artificial aggregator or copying old public sources.

No solver, numerical model change, or frozen-input mutation was used. The result gives a finite constructive chain and an exact obstruction to its specified continuation. It supplies no accepted cycle, decimal Lychrel witness,196 entry, or decision of the196 conjecture.

## Original repository gate

`python3 tools/verify.py --changed 037f4dff9b3e5599c0e39300dfbbe2da416f2a47` passed: 4 builds/4 fresh official kernel replays/11 audits;75.543500seconds wall,51.346193seconds CPU,482088KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.
