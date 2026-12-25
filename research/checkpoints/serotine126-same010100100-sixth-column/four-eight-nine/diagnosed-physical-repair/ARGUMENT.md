# FourEight physical: diagnosed proof-site repair

Status: SOURCE_REPAIR_NATIVE_PENDING. P196 remains unresolved.

## Preserved mathematical contract

The endpoint `P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnFourEightPhysical.nine_step_four_eight_nine_fifth_exclusion` retains the exact original admissible state `s`, initial width `L`, nine actual carry bits `010100100`, seven head pairs, third-coordinate support, whole terminal-row bound, initial fourth coordinate in {4,8}, 和 SAME row-six fourth coordinate9. Its conclusion remains that SAME row-six fifth coordinate is different from6,7,13.

The complete public declaration is unchanged. The original imported audit is unchanged. Every private helper, accepted-provider call, actual row/cut alias, conditional future-prefix proof 和 final raw-arithmetic call is unchanged. This repair introduces no mathematical hypothesis or new dependency.

## Original observed failure

Original run51786566737/job160097955020/head765910a742a54eee381c1146457a0306bd2ed3cd failed the first compile after304.39292926seconds. No target object was produced; replay/audit were unattempted. Small45 was unattempted.

The authentic full record is commitf4a6bdb68dfeee20e043ff8d6d51039fd7dff0c6 at `research/checkpoints/serotine95-final2-physical-gate/evidence/run-51786566737-1/ORIGINAL_FAILURE.json`. Its exact pin is retained in DIAGNOSIS.json. The rendered excerpt has timestamps removed 和 is not represented as raw compiler-log bytes.

Four unnecessarySimpa diagnostics occur at original530,533,536,539. The actual failed omega at551 treats `W 9` 和 `(iterPairs s L 9).fst` as separate atoms. Later diagnostics report4,000,000-heartbeat exhaustion at whnf at557/232, then an unknown endpoint at628.

## Exact repairs

1. The four carry identities already reduce to closed divisions17/10=1,15/10=1,9/10=0,10/10=1 after their actual fourth/low-carry substitutions. Each proof now uses `simp only` with those same two equalities 和 `Nat.reduceAdd, Nat.reduceDiv`. Their statements remain unchanged.

2. The carry-bound index obligation is `W k - 6 ≤ W k`. The existing `carry_bounded` call now receives `Nat.sub_le (W k) 6` directly. The admissibility proof 和 actual carry index are unchanged.

3. The row-three coordinate bound needs `4 < W 3`. It now receives `Nat.lt_of_lt_of_le (by decide : 4 < 6) (hf 3).1`, using the existing SAME-row width-six bound.

4. The terminal-coordinate bound first names `h49 : 4 < W 9` with the same direct transitivity proof, then applies `hterminal 4 h49`. Since `W` is the existing exact iterPairs-width alias, ordinary definitional equality supplies the terminal premise. There is no arithmetic search over unrelated fifth/sixth equations.

These are seven exact textual replacements, with whole-source forward/inverse reconstruction in SOURCE_DELTA.json. The private growth_1199 statement/body 和 its original call remain unchanged.

## Verification boundary

The source edits remove four observed lint forms 和 the observed broad-context width search. Two other nearby simple bound searches are replaced with direct proof terms. No profiler measured which portion consumed the earlier heartbeat budget; this packet does not claim the later heartbeat failure has been resolved. The unchanged strict native gate must determine that.

The original4,000,000-heartbeat option, all imports/options, strict gate flags, resource caps 和 axiom query remain unchanged. There is no linter suppression. No native invocation, accepted arithmetic rerun, artifact retrieval, registry mutation or active workflow change occurred during authoring.

## Exact retained full type

```lean
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)
    (hclock : ∀ k : Fin 9,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      (iterPairs s L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs s L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)
    (hterminal : ∀ i, i < (iterPairs s L 9).1 →
      (iterPairs s L 9).2 i ≤ 9)
    (hs3 : s 3 = 4 ∨ s 3 = 8) (hq3 : (iterPairs s L 6).2 3 = 9) :
    (iterPairs s L 6).2 4 ≠ 6 ∧
    (iterPairs s L 6).2 4 ≠ 7 ∧
    (iterPairs s L 6).2 4 ≠ 13
```
