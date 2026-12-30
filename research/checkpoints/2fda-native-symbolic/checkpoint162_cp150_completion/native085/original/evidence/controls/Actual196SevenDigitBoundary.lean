import P196.Actual196SourceNineE8ThirdTwelveRestriction

/-!
Exact width-seven boundary for actual canonical rows of the196 orbit.
The existing global width bound reduces this boundary to the first18 ages.
The finite table is only a boundary calculation, not an all-time196 claim.
It permits predecessor descent at the two saved reflection-compatible
seven-column rows without assuming that the current width exceeds seven.
All providers are accepted imports and are not rebuilt.
-/
namespace Actual196SevenDigitBoundary

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open DecimalQuantitativeMass

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem early_width_seven_table :
    ∀ t : Fin 18, decimalLength (orbit 196 t.val) = 7 → t.val = 8 := by
  intro t hlen
  have ht : t.val < 18 := t.isLt
  have hcases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 5 ∨ t.val = 6 ∨ t.val = 7 ∨ t.val = 8 ∨ t.val = 9 ∨ t.val = 10 ∨ t.val = 11 ∨ t.val = 12 ∨ t.val = 13 ∨ t.val = 14 ∨ t.val = 15 ∨ t.val = 16 ∨ t.val = 17 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hvalue : orbit 196 0 = 196 := by decide +kernel
    have hlength : decimalLength 196 = 3 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 1 = 887 := by decide +kernel
    have hlength : decimalLength 887 = 3 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 2 = 1675 := by decide +kernel
    have hlength : decimalLength 1675 = 4 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 3 = 7436 := by decide +kernel
    have hlength : decimalLength 7436 = 4 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 4 = 13783 := by decide +kernel
    have hlength : decimalLength 13783 = 5 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 5 = 52514 := by decide +kernel
    have hlength : decimalLength 52514 = 5 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 6 = 94039 := by decide +kernel
    have hlength : decimalLength 94039 = 5 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 7 = 187088 := by decide +kernel
    have hlength : decimalLength 187088 = 6 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · exact h
  · have hvalue : orbit 196 9 = 10755470 := by decide +kernel
    have hlength : decimalLength 10755470 = 8 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 10 = 18211171 := by decide +kernel
    have hlength : decimalLength 18211171 = 8 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 11 = 35322452 := by decide +kernel
    have hlength : decimalLength 35322452 = 8 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 12 = 60744805 := by decide +kernel
    have hlength : decimalLength 60744805 = 8 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 13 = 111589511 := by decide +kernel
    have hlength : decimalLength 111589511 = 9 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 14 = 227574622 := by decide +kernel
    have hlength : decimalLength 227574622 = 9 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 15 = 454050344 := by decide +kernel
    have hlength : decimalLength 454050344 = 9 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 16 = 897100798 := by decide +kernel
    have hlength : decimalLength 897100798 = 9 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
  · have hvalue : orbit 196 17 = 1794102596 := by decide +kernel
    have hlength : decimalLength 1794102596 = 10 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction

private def eighthDigits (i : Nat) : Nat :=
  [9,6,8,7,6,0,1].getD i 0

private theorem eighth_digits_bounded :
    ∀ i, i < 7 → eighthDigits i ≤ 9 := by
  have finite_bound : ∀ i : Fin 7, eighthDigits i.val ≤ 9 := by
    decide +kernel
  intro i hi
  exact finite_bound ⟨i,hi⟩

theorem actual_width_seven_time_exact
    (t : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d 7) : t = 8 := by
  obtain ⟨e,W,he,hlo,_hup⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : W = 7 :=
    (decimalLength_of_canonical _ _ _ he).symm.trans
      (decimalLength_of_canonical _ _ _ hd)
  rw [hW] at hlo
  have ht : t < 18 := by omega
  exact early_width_seven_table ⟨t,ht⟩
    (decimalLength_of_canonical _ _ _ hd)

theorem actual_width_seven_prefix
    (t : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d 7) :
    wordPrefix (columnSum d 7) 7 = [10,6,14,14,14,6,10] := by
  have ht := actual_width_seven_time_exact t d hd
  have hvalue : value d 7 = value eighthDigits 7 := by
    rw [hd.2.2.2,ht]
    decide +kernel
  have hdigits := value_injective d eighthDigits 7
    hd.2.1 eighth_digits_bounded hvalue
  change [d 0+d 6,d 1+d 5,d 2+d 4,d 3+d 3,
    d 4+d 2,d 5+d 1,d 6+d 0] = [10,6,14,14,14,6,10]
  rw [hdigits 0 (by decide),hdigits 1 (by decide),
    hdigits 2 (by decide),hdigits 3 (by decide),
    hdigits 4 (by decide),hdigits 5 (by decide),hdigits 6 (by decide)]
  decide +kernel

theorem actual_seven_noninitial_prefix_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p)
    (hne : p ≠ [10,6,14,14,14,6,10]) : 8 ≤ L := by
  by_cases hlarge : 8 ≤ L
  · exact hlarge
  · have hLeq : L = 7 := by omega
    subst L
    exact False.elim (hne (hp.symm.trans (actual_width_seven_prefix t d hd)))

theorem actual_saved_reflective_seven_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = p)
    (hmem : p ∈ [[2,4,15,15,15,4,2],[2,7,5,11,5,7,2]]) : 8 ≤ L := by
  apply actual_seven_noninitial_prefix_width t L d p hL hd hp
  intro heq
  have hbad : [10,6,14,14,14,6,10] ∈
      [[2,4,15,15,15,4,2],[2,7,5,11,5,7,2]] := by
    simpa only [heq] using hmem
  exact (by decide : ¬ ([10,6,14,14,14,6,10] ∈
    [[2,4,15,15,15,4,2],[2,7,5,11,5,7,2]])) hbad

#print axioms actual_width_seven_time_exact
#print axioms actual_width_seven_prefix
#print axioms actual_seven_noninitial_prefix_width
#print axioms actual_saved_reflective_seven_width

end Actual196SevenDigitBoundary
