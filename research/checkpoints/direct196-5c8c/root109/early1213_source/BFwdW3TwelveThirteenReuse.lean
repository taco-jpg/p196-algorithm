import P196.Direct196Overflow.BFwdW3LateTwelveThirteenReuse

/-!
# Finite early certificate and all-time reuse for the1213 family

The new finite claim checks exactly t=0,...,99 on the numeric orbit.
Its structural48-digit width budget is checked through exact value and positive
leading digit in every row; it is not a premise or an unchecked width bound.
The existing canonical-uniqueness theorem transfers each checked decimal row
to the supplied actual representation. The accepted iterPairs bridge is not
reproved. Times at least100 use the separate frozen late reuse interface.

This source does not import the pending335/338 obstruction chain. The finite
numeric observation is converted to a proof only when this source is checked.
-/

namespace Direct196Overflow.BFwdW3TwelveThirteenReuse

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection
open SevenColumnKernel.PalindromeBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private def numericDigit (n i : Nat) : Nat := (n / 10^i) % 10

private def widthWithin : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n =>
      if n = 0 then 0 else widthWithin fuel (n/10) + 1

private def earlyGood (n : Nat) : Bool :=
  let W := widthWithin 48 n
  let e := numericDigit n
  decide (3 ≤ W ∧
    0 < e (W-1) ∧
    value e W = n ∧
    wordPrefix (columnSum e W) 3 ≠ [12,13,3] ∧
    wordPrefix (columnSum e W) 3 ≠ [12,13,12])

set_option maxHeartbeats 0 in
private theorem early_prefixes_checked :
    ∀ t : Fin 100, earlyGood (orbit 196 t.val) = true := by
  decide +kernel

private theorem actual_early_twelve_thirteen_absent
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (ht : t < 100) :
    wordPrefix (columnSum d L) 3 ≠ [12,13,3] ∧
      wordPrefix (columnSum d L) 3 ≠ [12,13,12] := by
  let n := orbit 196 t
  let W := widthWithin 48 n
  let e := numericDigit n
  have checked : 3 ≤ W ∧
      0 < e (W-1) ∧
      value e W = n ∧
      wordPrefix (columnSum e W) 3 ≠ [12,13,3] ∧
      wordPrefix (columnSum e W) 3 ≠ [12,13,12] :=
    of_decide_eq_true (early_prefixes_checked ⟨t,ht⟩)
  have hnumeric : Canonical (orbit 196 t) e W := by
    refine ⟨by omega, ?_, checked.2.1, checked.2.2.1⟩
    intro i _hi
    dsimp [e,numericDigit]
    omega
  obtain ⟨width,digits⟩ := canonical_unique hcan hnumeric
  have room : 3 ≤ L := by omega
  have columns : ∀ i, i < L →
      columnSum d L i = columnSum e W i := by
    intro i hi
    have reflected : L-1-i < L := by omega
    change d i + d (L-1-i) = e i + e (W-1-i)
    rw [← width,digits i hi,digits (L-1-i) reflected]
  have samePrefix : wordPrefix (columnSum d L) 3 =
      wordPrefix (columnSum e W) 3 := by
    simp only [wordPrefix_eq_range_map]
    apply List.map_congr_left
    intro i hi
    have hi3 := List.mem_range.mp hi
    exact columns i (by omega)
  constructor
  · intro h
    exact checked.2.2.2.1 (samePrefix.symm.trans h)
  · intro h
    exact checked.2.2.2.2 (samePrefix.symm.trans h)

/-- All-time1213-family exclusion, with no width, clock or fourth premise.
The early case is the new bounded numerical certificate; the late case is
reuse of an already absent key in the accepted FwdW3 invariant. -/
theorem actual_twelve_thirteen_three_family_impossible
    (t L j : Nat) (d : Nat → Nat)
    (hj : j < 2)
    (hcan : Canonical (orbit 196 t) d L)
    (hhead : wordPrefix (columnSum d L) 3 = [12,13,3+9*j]) : False := by
  by_cases ht : 100 ≤ t
  · exact
      _root_.Direct196Overflow.BFwdW3LateTwelveThirteenReuse.actual_late_twelve_thirteen_three_family_impossible
        t L j d hj hcan ht hhead
  · have absent := actual_early_twelve_thirteen_absent t L d hcan (by omega)
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · change wordPrefix (columnSum d L) 3 = [12,13,3] at hhead
      exact absent.1 hhead
    · change wordPrefix (columnSum d L) 3 = [12,13,12] at hhead
      exact absent.2 hhead

#print axioms actual_twelve_thirteen_three_family_impossible

end Direct196Overflow.BFwdW3TwelveThirteenReuse
