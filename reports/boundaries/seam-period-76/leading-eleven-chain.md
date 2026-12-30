# Nine original edges from the repaired leading11 family

**LEAN-VERIFIED:** 5 new modules /11 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

## Exact complete-word construction

For every finite coefficient word `B` bounded by18, define

```lean
K   := [11,10,12,10] ++ B ++ [3,9,10,4]
Q7  := incomingTail 16 5 K
Q8  := tailOut 16 5 K
Q9  := tailTenOut (tailOutCore 16 5 K)
Q10 := oddNineOut Q9
Q11 := nextSeam 10 Q10
Q12 := oddNineOut Q11
Q13 := nextSeam 12 Q12
Q14 := oddThirteenOut Q13
Q15 := nextSeam 14 Q14
Q16 := nextSeam 15 Q15
```

`leading11_nine_original_edges` proves all nine original checker propositions

```lean
mwedgeOK 10 (localEdge t Qt Q(t+1)) = true
```

for the displayed complete words at phases7 through15. The final theorem is an explicit conjunction of those nine checker propositions. Every junction uses exactly the previous edge's complete target. It assumes only the bound on `B`; it assumes no carry values, intermediate acceptance, or prescribed intermediate remainder.

`incomingTail 16 5 K` is the raw source `[8,16] ++ K ++ [5]`. When `B.length = 7`, its length is18. `leading11_nine_width18` applies existing accepted-width preservation successively to prove that all ten complete words `Q7` through `Q16` have length18.

## Left prefix repair

The new leading block `[11,10,12,10]` controls several adjacent coefficients together. The exact prefix propagation is:

| Complete normalized word | Proved prefix |
| --- | --- |
| `tailOutCore 16 5 K` | `[13,4,2,6,w]`, `1 ≤ w ≤ 2` |
| `Q9` | `[12,8,6,8,v]`, `7 ≤ v ≤ 8` |
| `Q10` | `[5,17,12,16,n]`, `14 ≤ n ≤ 17` |
| `Q11` | `[11,13,11,10,m]`, `12 ≤ m ≤ 15` |
| `Q12` | `[4,8,4,2]` |
| `Q13` | `[6,12,12,6]` |
| `Q14` | `[13,5,5]` |
| `Q15` | `[11,9,10]` |

Every unshown remainder is derived from the full actual normalization, zip window, and prescribed `nextSeam` take/drop operation. The proofs use the original phase10 inlets0/1, phase12 inlets0/1, and phase14 inlets0/0. The phase14 projection proves that the final remainder `A` in `Q15=[11,9,10]++A` is bounded; it uses actual normalization digits and actual border digits.

The intermediate bounds used in this transport come from already proved original edges7–14. The phase15 prefix argument does not assume phase15 acceptance.

## Shared right suffix and prior arithmetic

The existing `mid39104_phase10_suffix` theorem applies to the same source `K` and gives

```lean
Q10 = D ++ [0,1,1,4]
```

with bounded `D`. The new left-prefix theorem gives the exact same `Q10` a first coefficient5. The assembly rewrites these equalities for one complete word before applying the continuation theorem. It does not independently splice a left witness and a right witness.

`Terminal39104Continuation.head5to6_0114_five_edges` collects previously proved right-side results into a common interface: bounded `D++[0,1,1,4]` with head5 or6 supplies original edges10–14. It reuses the established suffix transformations

```text
[0,1,1,4] → [1,2,5] → [z,4,10] → [z+4,5] → [10],  2 ≤ z ≤ 3.
```

The prior normalizations and discarded borders remain in those imported theorems. This module is an assembly of that earlier arithmetic, with a head5..6 interface. The new mathematical content lies in the repaired left block, its exact transport, the actual phase15 sufficient condition, and their composition.

## Original phase15 acceptance

`phase15_reset_11910_accepted` proves a separate sufficient condition for every bounded `A`. Set

```lean
e := (norm 10 A.reverse 0).2
c := (norm 10 A 1).2
```

The two complete normalizations of `[11,9,10]++A` are

```lean
norm 10 ([11,9,10] ++ A) 0 =
  ([1,0,1] ++ (norm 10 A 1).1, c)

norm 10 ([11,9,10] ++ A).reverse 0 =
  ((norm 10 A.reverse 0).1 ++ [e,0,2], 1)
```

Both `c` and `e` are actual exits bounded by1. The fixed10 forces carry1 into9; the resulting carry1 enters11 and gives whole high exit1. At original phase15, the prefix guard accepts that high exit, both low-exit cases satisfy the suffix guard, the high left border is empty, and the required target left border is `[3]`.

The proof retains the whole window:

```lean
middleWindow 15 ([11,9,10] ++ A) = 3 :: fifteenResetOut A
```

where

```lean
fifteenResetOut A :=
  [0, 1 + (norm 10 A.reverse 0).2] ++
    List.zipWith (· + ·)
      ((norm 10 A 1).1 ++ [5 + (norm 10 A 1).2])
      ((norm 10 A.reverse 0).1.reverse ++ [5])
```

Thus the discarded left coefficient3 is explicitly present before the original checker equivalence is applied. The assembly then uses `accepted_iff_nextSeam` to identify this full explicit target with `Q16=nextSeam 15 Q15`.

## Modules and verification

All theorem namespaces remain `N76FlexibleCaps`.

| Module | Registered endpoints |
| --- | --- |
| [LeadingElevenPrefix.lean](../../../lean/P196/Boundaries/Seam76/Leading11Chain/LeadingElevenPrefix.lean) | `leading11_phase10_prefix` |
| [Terminal39104Continuation.lean](../../../lean/P196/Boundaries/Seam76/Leading11Chain/Terminal39104Continuation.lean) | `head5to6_0114_five_edges` |
| [LeadingElevenTransport.lean](../../../lean/P196/Boundaries/Seam76/Leading11Chain/LeadingElevenTransport.lean) | `phase10_prefix_5171216`, `phase11_prefix_11131110`, `phase12_prefix_4842`, `phase13_prefix_612126`, `phase14_prefix_1355` |
| [PhaseFifteenReset.lean](../../../lean/P196/Boundaries/Seam76/Leading11Chain/PhaseFifteenReset.lean) | `phase15_reset_11910_accepted` |
| [LeadingElevenAssembly.lean](../../../lean/P196/Boundaries/Seam76/Leading11Chain/LeadingElevenAssembly.lean) | `leading11_phase15_source`, `leading11_nine_original_edges`, `leading11_nine_width18` |

The single registry root is `P196.Boundaries.Seam76.Leading11Chain.LeadingElevenAssembly`; its exact local closure contains these five modules. Current external imports use `P196.Boundaries.Seam76.TenEdgeChain.TailFivePhaseFourteen` and `P196.Boundaries.Seam76.TenEdgeChain.PhaseFourteenTailTen`. Their original published module identities were `P196.N76TenEdgeChain.TailFivePhaseFourteen` and `P196.N76TenEdgeChain.PhaseFourteenTailTen` at commit `7fe3c5dbf833f9018f0013d3ec7a0abe5d5f925a`. Their bodies match the reviewed private dependencies. No dependency source is duplicated in this package.

All five final sources have one successful Lean4.19.0 build and one official `lean4checker` replay. The eleven endpoints use only `propext` and `Quot.sound`. Each invocation used one CPU, an8GiB memory limit, and 1200-second CPU/wall limits. Total successful wall time was14.750434s, CPU time11.715274s, and peak memory471108KiB.

Four failed preliminary builds remain pinned with their source snapshots, logs, and receipts. The final repairs addressed reversed-list append matching, rewriting full normalization/window equalities before projection, typed suffix-frame propositions, and reduction of the assembly's closed head goal. Failed logs are separate from successful proof evidence. The final sources contain no `sorry`, `admit`, `native_decide`, or added axiom.

The independent source review checked375 pinned artifacts, including all323 unchanged prior pins. The publication manifest records the seven import substitutions, unchanged proof bodies, exact endpoint closure, dependencies, and every retained attempt. Packaging adds no build, replay, numerical query, or public repository mutation.

## Scope

This result proves a finite sequence of nine original edges beginning at phase7. It proves no predecessor before7, acceptance of original phase16, return to an earlier word, closed76/228 seam, arbitrary N228 solution, ordinary196 orbit membership, or decision of P196. The earlier leading10 and leading12 obstructions remain unchanged with their original scopes.

Current follow-through: [N76ForwardSeventeen](forward-families-through-phase17.md) proves `leading11_ten_original_edges` for this same `elevenMiddle B`, extending it through original phase16. Its changed compatible11 family reaches phase17 only with the additional `[1,2]` suffix. These are registered companion extensions; the original nine-edge theorem and its range remain unchanged.

## Original repository gate

`python3 tools/verify.py --changed 1438b43f568da4221852e3881662e294aa525f88` passed: 5 builds/5 fresh official kernel replays/11 audits;55.942841seconds wall,55.126291seconds CPU,487312KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.
