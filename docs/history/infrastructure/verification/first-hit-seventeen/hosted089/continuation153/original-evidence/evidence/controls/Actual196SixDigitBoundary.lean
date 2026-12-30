import P196.Agent104P620Witness.ActualPrefix

/-!
Exact width-six boundary for actual canonical rows of the 196 orbit.
The accepted numeric width bound reduces this boundary to the first 14 ages.
The resulting canonical folded row is [9,16,7,7,16,9].

The proof architecture is attributed to the accepted width-seven boundary
P196.Actual196SevenDigitBoundary, source
c0727b45afd9729dfe848c6d16cd2ec4a2f8de16. That architecture has no new
helper credit here. Its accepted theorems are not restated or rerun.
This module certifies only the width-six boundary and its immediate
noninitial-prefix consequence; it makes no all-time exclusion claim.
-/
namespace Actual196SixDigitBoundary

open Lychrel196 DecimalDigits SevenColumnProjection DecimalQuantitativeMass

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem early_width_six_table :
    ∀ t : Fin 14, decimalLength (orbit 196 t.val) = 6 → t.val = 7 := by
  intro t hlen
  have ht : t.val < 14 := t.isLt
  have hcases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 5 ∨ t.val = 6 ∨ t.val = 7 ∨ t.val = 8 ∨ t.val = 9 ∨ t.val = 10 ∨ t.val = 11 ∨ t.val = 12 ∨ t.val = 13 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · exact h
  · have hvalue : orbit 196 8 = 1067869 := by decide +kernel
    have hlength : decimalLength 1067869 = 7 := by
      simp [decimalLength]
    rw [h,hvalue,hlength] at hlen
    contradiction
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

private def seventhDigits (i : Nat) : Nat :=
  [8,8,0,7,8,1].getD i 0

private theorem seventh_digits_bounded :
    ∀ i, i < 6 → seventhDigits i ≤ 9 := by
  have finite_bound : ∀ i : Fin 6, seventhDigits i.val ≤ 9 := by
    decide +kernel
  intro i hi
  exact finite_bound ⟨i,hi⟩

theorem actual_width_six_time_exact
    (t : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d 6) : t = 7 := by
  obtain ⟨e,W,he,hlo,_hup⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : W = 6 :=
    (decimalLength_of_canonical _ _ _ he).symm.trans
      (decimalLength_of_canonical _ _ _ hd)
  rw [hW] at hlo
  have ht : t < 14 := by omega
  exact early_width_six_table ⟨t,ht⟩
    (decimalLength_of_canonical _ _ _ hd)

theorem actual_width_six_prefix
    (t : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d 6) :
    wordPrefix (columnSum d 6) 6 = [9,16,7,7,16,9] := by
  have ht := actual_width_six_time_exact t d hd
  have hvalue : value d 6 = value seventhDigits 6 := by
    rw [hd.2.2.2,ht]
    decide +kernel
  have hdigits := value_injective d seventhDigits 6
    hd.2.1 seventh_digits_bounded hvalue
  change [d 0+d 5,d 1+d 4,d 2+d 3,d 3+d 2,d 4+d 1,d 5+d 0] =
    [9,16,7,7,16,9]
  rw [hdigits 0 (by decide),hdigits 1 (by decide),
    hdigits 2 (by decide),hdigits 3 (by decide),
    hdigits 4 (by decide),hdigits 5 (by decide)]
  decide +kernel

theorem actual_six_noninitial_prefix_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = p)
    (hne : p ≠ [9,16,7,7,16,9]) : 7 ≤ L := by
  by_cases hlarge : 7 ≤ L
  · exact hlarge
  · have hLeq : L = 6 := by omega
    subst L
    exact False.elim (hne (hp.symm.trans (actual_width_six_prefix t d hd)))

#print axioms actual_width_six_time_exact
#print axioms actual_width_six_prefix
#print axioms actual_six_noninitial_prefix_width

end Actual196SixDigitBoundary
