import P196.Direct196Overflow.ForwardPrefix
import P196.Actual196NongrowthAdjacency.FwdW3ContinuationRows

/-!
SOURCE_ONLY_UNCOMPILED. The original forward invariant is reused after time100.
The three newly scoped early absences are checked on the original numerical
orbit, with complete decimal value and leading-digit validation in every row.
The48-position structural budget is checked, not assumed to be a width bound.
The finite representation method follows the separately published1213 packet;
none of that packet's pending results is imported or counted as established.
-/
namespace P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn.Certificate Agent124.CodeCert
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def decimalDigit (n i : Nat) : Nat := (n / 10^i) % 10

private def widthWithin : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n => if n=0 then 0 else widthWithin fuel (n/10)+1

private def earlyGood (n : Nat) : Bool :=
  let W := widthWithin 48 n
  let e := decimalDigit n
  decide (3≤W ∧ 0<e (W-1) ∧ value e W=n ∧
    wordPrefix (columnSum e W) 3≠[18,8,3] ∧
    wordPrefix (columnSum e W) 3≠[18,8,12] ∧
    wordPrefix (columnSum e W) 3≠[5,3,15])

set_option maxHeartbeats 0 in
private theorem early_rows_checked :
    ∀ t : Fin 100, earlyGood (orbit 196 t.val)=true := by
  decide +kernel

private theorem actual_early_absent
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L) (ht : t<100) :
    wordPrefix (columnSum d L) 3≠[18,8,3] ∧
    wordPrefix (columnSum d L) 3≠[18,8,12] ∧
    wordPrefix (columnSum d L) 3≠[5,3,15] := by
  let n := orbit 196 t
  let W := widthWithin 48 n
  let e := decimalDigit n
  have checked : 3≤W ∧ 0<e (W-1) ∧ value e W=n ∧
      wordPrefix (columnSum e W) 3≠[18,8,3] ∧
      wordPrefix (columnSum e W) 3≠[18,8,12] ∧
      wordPrefix (columnSum e W) 3≠[5,3,15] :=
    of_decide_eq_true (early_rows_checked ⟨t,ht⟩)
  have numeric : Canonical (orbit 196 t) e W := by
    refine ⟨by omega, ?_, checked.2.1, checked.2.2.1⟩
    intro i _hi
    dsimp [e,decimalDigit]
    omega
  obtain ⟨width,digits⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hcan numeric
  have room : 3≤L := by omega
  have columns : ∀ i, i<L → columnSum d L i=columnSum e W i := by
    intro i hi
    have reflected : L-1-i<L := by omega
    change d i+d (L-1-i)=e i+e (W-1-i)
    rw [← width,digits i hi,digits (L-1-i) reflected]
  have samePrefix : wordPrefix (columnSum d L) 3=wordPrefix (columnSum e W) 3 := by
    simp only [wordPrefix_eq_range_map]
    apply List.map_congr_left
    intro i hi
    have small := List.mem_range.mp hi
    exact columns i (by omega)
  refine ⟨?_,?_,?_⟩
  · intro h
    exact checked.2.2.2.1 (samePrefix.symm.trans h)
  · intro h
    exact checked.2.2.2.2.1 (samePrefix.symm.trans h)
  · intro h
    exact checked.2.2.2.2.2 (samePrefix.symm.trans h)

private theorem eighteen_eight_lookups :
    lookupC Agent124.FwdW3.fset (wordCode [18,8,3])=none ∧
    lookupC Agent124.FwdW3.fset (wordCode [18,8,12])=none := by
  constructor <;> decide

private theorem actual_late_absent
    (t L : Nat) (w : List Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L) (ht : 100≤t)
    (hprefix : wordPrefix (columnSum d L) 3=w)
    (absent : lookupC Agent124.FwdW3.fset (wordCode w)=none) : False := by
  have member := (Direct196Overflow.ForwardPrefix.late_prefix_mem t L d hcan ht).2
  unfold Agent124.Forward.Mem at member
  rw [hprefix,absent] at member
  exact Bool.false_ne_true member

theorem actual_eighteen_eight_small_impossible
    (t L b : Nat) (d : Nat → Nat) (hb : b<2)
    (hcan : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 3=[18,8,3+9*b]) : False := by
  have bits : b=0 ∨ b=1 := by omega
  rcases bits with rfl | rfl
  · change wordPrefix (columnSum d L) 3=[18,8,3] at hprefix
    by_cases late : 100≤t
    · exact actual_late_absent t L [18,8,3] d hcan late hprefix eighteen_eight_lookups.1
    · exact (actual_early_absent t L d hcan (by omega)).1 hprefix
  · change wordPrefix (columnSum d L) 3=[18,8,12] at hprefix
    by_cases late : 100≤t
    · exact actual_late_absent t L [18,8,12] d hcan late hprefix eighteen_eight_lookups.2
    · exact (actual_early_absent t L d hcan (by omega)).2.1 hprefix

theorem actual_five_three_fifteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 3=[5,3,15]) : False := by
  by_cases late : 100≤t
  · exact actual_late_absent t L [5,3,15] d hcan late hprefix
      FwdW3ContinuationRows.five_three_fifteen_absent
  · exact (actual_early_absent t L d hcan (by omega)).2.2 hprefix

end P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion

#print axioms P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion.actual_eighteen_eight_small_impossible
#print axioms P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion.actual_five_three_fifteen_impossible
