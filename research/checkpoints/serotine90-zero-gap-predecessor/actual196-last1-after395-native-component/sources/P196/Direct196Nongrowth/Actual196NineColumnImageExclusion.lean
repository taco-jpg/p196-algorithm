import P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction

namespace P196.Direct196Nongrowth.Actual196NineColumnImageExclusion
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! The supplied canonical original196 row needs only enough visible columns.
The SAME actual predecessor and generated successor are identified through
canonical width and the established pair-sum uniqueness API. Source-only
until native compile/replay/imported audit; no whole first-hit exclusion. -/
theorem actual196_nine_prefix_excluded
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical (orbit 196 t) d L) (hL : 9 ≤ L) :
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6,columnSum d L 7,columnSum d L 8] ≠ [10,5,12,11,4,9,13,5,0] := by
  intro hp
  by_cases hNine : L = 9
  · subst L
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
    have h8 := congrArg (fun xs : List Nat => xs.getD 8 0) hp
    change columnSum d 9 0 = 10 at h0
    change columnSum d 9 8 = 0 at h8
    have hs := columnSum_symmetric d 9 0 (by decide)
    change columnSum d 9 0 = columnSum d 9 8 at hs
    omega
  have hTen : 10 ≤ L := by omega
  cases t with
  | zero =>
    have hWidth : DecimalQuantitativeMass.decimalLength 196 = L :=
      DecimalQuantitativeMass.decimalLength_of_canonical 196 d L hc
    obtain ⟨e, W, he, _hLower, hUpper⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds 0
    have hBaseWidth : DecimalQuantitativeMass.decimalLength 196 = W :=
      DecimalQuantitativeMass.decimalLength_of_canonical 196 e W he
    omega
  | succ t =>
    obtain ⟨e, W, he, _hLower, _hUpper⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds t
    let q := columnSum e W
    have hq : Admissible W q :=
      NormalizationBridge.canonical_admissible (orbit 196 t) e W he
    obtain ⟨a, ha, hrep⟩ :=
      representation_next (orbit 196 t) e q W he (fun _ _ => rfl)
    change Canonical (step (orbit 196 t)) d L at hc
    have hWidth : nextWidth q W = L :=
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 t)) a (nextWidth q W) ha).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (step (orbit 196 t)) d L hc)
    have hWidthBound : nextWidth q W ≤ W + 1 := by
      unfold nextWidth
      split <;> omega
    have hOldWidth : 9 ≤ W := by omega
    rw [hWidth] at ha hrep
    have hColumns : ∀ i, i < L → columnSum a L i = columnSum d L i :=
      (ReverseAddInverse.same_width_step_eq_iff_pair_sums
        (step (orbit 196 t)) (step (orbit 196 t)) a d L ha hc).mp rfl
    have hJoin : ∀ i, i < L → nextColumns q W i = columnSum d L i := by
      intro i hi
      exact (hrep i hi).symm.trans (hColumns i hi)
    apply P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction.nine_column_prefix_impossible q W hq hOldWidth
    calc
      [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,nextColumns q W 3,nextColumns q W 4,nextColumns q W 5,nextColumns q W 6,nextColumns q W 7,nextColumns q W 8] = [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6,columnSum d L 7,columnSum d L 8] := by
        rw [hJoin 0 (by omega),hJoin 1 (by omega),hJoin 2 (by omega),
          hJoin 3 (by omega),hJoin 4 (by omega),hJoin 5 (by omega),
          hJoin 6 (by omega),hJoin 7 (by omega),hJoin 8 (by omega)]
      _ = [10,5,12,11,4,9,13,5,0] := hp

#print axioms P196.Direct196Nongrowth.Actual196NineColumnImageExclusion.actual196_nine_prefix_excluded

end P196.Direct196Nongrowth.Actual196NineColumnImageExclusion
