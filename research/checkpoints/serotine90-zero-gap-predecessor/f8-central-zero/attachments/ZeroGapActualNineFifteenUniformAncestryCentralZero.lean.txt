import P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory
import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero

/-!
SOURCE_ONLY_NATIVE_PENDING.
Actual decimal196 attachment of the uniform all-clock central-zero obstruction.
The accepted width bound and canonical length identity imply 4*j+21 <= k,
hence k >= 77 from j >= 14. No extra late-time or ancestor-existence
premise is needed. The accepted actual-history theorem supplies the SAME
rows at k-2 and k-1; one canonical row at k-3 supplies the remaining edge.
All output hypotheses concern the supplied current canonical columns p.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory
open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- A genuine canonical196 row cannot realize the specified variable-width
minimum-gap central-zero nine branch in the 8/7, 8/16 or 17/7 case. Its own actual predecessor history
supplies every row required by the uniform obstruction. -/
theorem actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible
    (k : Nat) (d p : Nat → Nat) (W j : Nat)
    (hcan : Canonical (orbit 196 k) d W)
    (hrep : ∀ i, i < W → columnSum d W i = p i)
    (hgeom : W = 2*j+14) (hj : 14 ≤ j)
    (hpNine : p 1 = 9)
    (hhead : nextColumns p W 0 = 9 ∧
      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)
    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)
    (hTail : nextColumns p W j = 4 ∧
      ((nextColumns p W (j+1) = 8 ∧
        (nextColumns p W (j+2) = 7 ∨
         nextColumns p W (j+2) = 16)) ∨
       (nextColumns p W (j+1) = 17 ∧
        nextColumns p W (j+2) = 7)) ∧
      nextColumns p W (j+3) = 5 ∧
      nextColumns p W (j+4) = 9 ∧
      nextColumns p W (j+5) = 13 ∧
      nextColumns p W (j+6) = 2) : False := by
  obtain ⟨e, V, he, _, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hVW : V = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e V he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 k) d W hcan)
  have hTime : 4*j+21 ≤ k := by omega
  have hk77 : 77 ≤ k := by omega
  have hk50 : 50 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hj4 : 4 ≤ j := by omega
  have hroom : j+1 < W := by omega
  obtain ⟨hp, hpNG, _, _, d2, d1, a, b, A, B,
      hd2, hd1, hrepA, hrepB, ha, hb, _, _, hwAB, hab,
      hwBP, hbp, _, _, _, _, _⟩ :=
    actual196_nine_prefix_four_predecessor_history
      k hk50 d p W j hcan hrep hj4 hroom
      hhead.1 hhead.2.1 hhead.2.2 hNines hTail.1
  obtain ⟨d3, Q, hd3, _, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k-3)
  let q : Nat → Nat := columnSum d3 Q
  have hrepQ : ∀ i, i < Q → columnSum d3 Q i = q i := fun _ _ => rfl
  have hq : Admissible Q q :=
    NormalizationBridge.canonical_admissible (orbit 196 (k-3)) d3 Q hd3
  have hstep3 : step (orbit 196 (k-3)) = orbit 196 (k-2) := by
    change orbit 196 ((k-3)+1) = orbit 196 (k-2)
    congr 1 <;> omega
  obtain ⟨f, hf, hfr⟩ :=
    representation_next (orbit 196 (k-3)) d3 q Q hd3 hrepQ
  have hfTime : Canonical (orbit 196 (k-2)) f (nextWidth q Q) := by
    simpa only [hstep3] using hf
  have hwQA : nextWidth q Q = A :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 (k-2)) f (nextWidth q Q) hfTime).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 (k-2)) d2 A hd2)
  have hfA : Canonical (orbit 196 (k-2)) f A := by
    simpa only [hwQA] using hfTime
  have hPair : ∀ i, i < A → columnSum f A i = columnSum d2 A i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (orbit 196 (k-2)) (orbit 196 (k-2)) f d2 A hfA hd2).mp rfl
  have hqa : ∀ i, i < A → nextColumns q Q i = a i := by
    intro i hi
    have hi' : i < nextWidth q Q := by omega
    have hr := hfr i hi'
    rw [hwQA] at hr
    exact hr.symm.trans ((hPair i hi).trans (hrepA i hi))
  exact nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors
    q a b p Q A B W j hq ha hb hp hwQA hwAB hwBP hqa hab hbp
    hgeom hj hpNG hpNine hhead hNines hTail

#print axioms actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero
