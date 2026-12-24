import P196.Direct196Overflow.AZeroMaskedCentreData

/-!
Candidate ordinary-kernel certificates for the saved finite ranges.
These declarations have not been compiled or replayed. No native_decide,
custom axiom, increased cap, or external result is used as a proof.
-/
namespace Direct196Overflow.AZeroMaskedCentre
set_option autoImplicit false
set_option Elab.async false

private theorem row0 : checkRow (savedRow 0) = true := by
  decide +kernel

private theorem row1 : checkRow (savedRow 1) = true := by
  decide +kernel

private theorem row2 : checkRow (savedRow 2) = true := by
  decide +kernel

private theorem row3 : checkRow (savedRow 3) = true := by
  decide +kernel

private theorem row4 : checkRow (savedRow 4) = true := by
  decide +kernel

private theorem row5 : checkRow (savedRow 5) = true := by
  decide +kernel

private theorem row6 : checkRow (savedRow 6) = true := by
  decide +kernel

private theorem row7 : checkRow (savedRow 7) = true := by
  decide +kernel

private theorem row8 : checkRow (savedRow 8) = true := by
  decide +kernel

private theorem row9 : checkRow (savedRow 9) = true := by
  decide +kernel

private theorem row10 : checkRow (savedRow 10) = true := by
  decide +kernel

private theorem row11 : checkRow (savedRow 11) = true := by
  decide +kernel

private theorem row12 : checkRow (savedRow 12) = true := by
  decide +kernel

private theorem row13 : checkRow (savedRow 13) = true := by
  decide +kernel

private theorem row14 : checkRow (savedRow 14) = true := by
  decide +kernel

private theorem row15 : checkRow (savedRow 15) = true := by
  decide +kernel

private theorem row16 : checkRow (savedRow 16) = true := by
  decide +kernel

private theorem row17 : checkRow (savedRow 17) = true := by
  decide +kernel

private theorem row18 : checkRow (savedRow 18) = true := by
  decide +kernel

private theorem row19 : checkRow (savedRow 19) = true := by
  decide +kernel

private theorem row20 : checkRow (savedRow 20) = true := by
  decide +kernel

private theorem row21 : checkRow (savedRow 21) = true := by
  decide +kernel

private theorem row22 : checkRow (savedRow 22) = true := by
  decide +kernel

private theorem row23 : checkRow (savedRow 23) = true := by
  decide +kernel

private theorem saved_closed (j : Nat) (hj : j < 24) :
    checkRow (savedRow j) = true := by
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23

private theorem binding50 : bindingCheck 5 0 = true := by decide +kernel
private theorem binding511 : bindingCheck 5 11 = true := by decide +kernel
private theorem binding60 : bindingCheck 6 0 = true := by decide +kernel

private theorem case_binding (m b : Nat) (hc : Cases m b) :
    bindingCheck m b = true := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact binding50
  · exact binding511
  · exact binding60

theorem finite_rows_closed (m b : Nat) (hc : Cases m b)
    (i : Nat) (hi : i < horizon m b) :
    checkRow (stepRow m b i) = true := by
  have hb := case_binding m b hc
  unfold bindingCheck at hb
  have hrow : stepRow m b i = savedRow (rowId m b i) ∧
      rowId m b i < 24 :=
    of_decide_eq_true ((List.all_eq_true.mp hb) i (List.mem_range.mpr hi))
  rw [hrow.1]
  exact saved_closed (rowId m b i) hrow.2

private theorem centre10 : checkCentre 10 = true := by
  decide +kernel

private theorem centre11 : checkCentre 11 = true := by
  decide +kernel

private theorem centre12 : checkCentre 12 = true := by
  decide +kernel

private theorem centre14 : checkCentre 14 = true := by
  decide +kernel

private theorem centre15 : checkCentre 15 = true := by
  decide +kernel

private theorem centre16 : checkCentre 16 = true := by
  decide +kernel

private theorem centre19 : checkCentre 19 = true := by
  decide +kernel

private theorem centre20 : checkCentre 20 = true := by
  decide +kernel

private theorem centre21 : checkCentre 21 = true := by
  decide +kernel

private theorem centre22 : checkCentre 22 = true := by
  decide +kernel

private theorem centre23 : checkCentre 23 = true := by
  decide +kernel

private theorem centre24 : checkCentre 24 = true := by
  decide +kernel

theorem finite_centres_closed (m b : Nat) (hc : Cases m b)
    (k : Nat) (hlo : m+5 ≤ k) (hhi : k ≤ horizon m b) :
    checkCentre (tableId m b k) = true := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change k ≤ 12 at hhi
    have hk : k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases hk with rfl | rfl | rfl
    · exact centre10
    · exact centre11
    · exact centre12
  · change k ≤ 12 at hhi
    have hk : k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases hk with rfl | rfl | rfl
    · exact centre14
    · exact centre15
    · exact centre16
  · change k ≤ 16 at hhi
    have hk : k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact centre19
    · exact centre20
    · exact centre21
    · exact centre22
    · exact centre23
    · exact centre24

#print axioms finite_rows_closed
#print axioms finite_centres_closed
end Direct196Overflow.AZeroMaskedCentre
