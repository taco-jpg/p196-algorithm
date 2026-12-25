import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
Symbolic necessary supports from six SAME-row recurrences alone.
The previous initial/sixth support premises and the final three edges
are not assumptions of this new theorem. Physical production of the
recurrences remains a separate obligation; no orbit membership is asserted.
-/

private theorem window (n : Nat) (hlo : 10 ≤ n) (hhi : n < 20) :
    n % 10 + 10 = n := by
  have hd : n / 10 = 1 := by omega
  have hm := Nat.mod_add_div n 10
  omega

private theorem low_fourth
    (x4 x5 b4 b5 : Nat)
    (hx4 : x4 ≤ 18) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (hc4 : 10 ≤ x4 + b4)
    (he4 : x5 = (x4 + 1) % 10 + (x4 + b4) % 10)
    (hc5 : 10 ≤ x5 + b5) : 14 ≤ x4 := by
  apply Decidable.byContradiction
  intro h
  have hm1 := window (x4 + 1) (by omega) (by omega)
  have hm2 := window (x4 + b4) (by omega) (by omega)
  omega

private theorem middle_support
    (x2 x3 x4 b2 b3 : Nat)
    (hx2 : x2 ≤ 18) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1)
    (hc2 : 10 ≤ x2 + b2)
    (he2 : x3 = (x2 + 1) % 10 + (x2 + b2) % 10)
    (he3 : x4 = (x3 + 1) % 10 + 6 + (x3 + b3) / 10)
    (hlo4 : 14 ≤ x4) : x2 = 13 ∨ x2 = 17 ∨ x2 = 18 := by
  have hlo2 : 10 ≤ x2 := by
    apply Decidable.byContradiction
    intro h
    have hx : x2 = 9 := by omega
    have hb : b2 = 1 := by omega
    have hy : x3 = 0 := by simpa only [hx, hb] using he2
    have hm : (x3 + 1) % 10 = 1 := by simp only [hy]
    have hd : (x3 + b3) / 10 = 0 := by omega
    omega
  have hm21 := window (x2 + 1) (by omega) (by omega)
  have hm22 := window (x2 + b2) (by omega) (by omega)
  have hrow3 : x3 + 19 = 2 * x2 + b2 := by omega
  have hlo13 : 13 ≤ x2 := by
    apply Decidable.byContradiction
    intro h
    have hx3 : x3 ≤ 6 := by omega
    have hm : (x3 + 1) % 10 = x3 + 1 := Nat.mod_eq_of_lt (by omega)
    have hd : (x3 + b3) / 10 = 0 := by omega
    omega
  have hgap : ¬ (14 ≤ x2 ∧ x2 ≤ 16) := by
    intro h
    rcases h with ⟨hlo, hhi⟩
    have hx3 : 9 ≤ x3 ∧ x3 ≤ 14 := by omega
    have hm := window (x3 + 1) (by omega) (by omega)
    have hd : (x3 + b3) / 10 ≤ 1 := by omega
    omega
  omega

private theorem fourth_from_thirteen
    (x3 x4 b2 b3 : Nat) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1)
    (he2 : x3 = (13 + 1) % 10 + (13 + b2) % 10)
    (he3 : x4 = (x3 + 1) % 10 + 6 + (x3 + b3) / 10) :
    x4 = 14 ∨ x4 = 15 := by
  have hm2 := window (13 + b2) (by omega) (by omega)
  have hc : (13 + 1) % 10 = 4 := rfl
  have hx3 : x3 = 7 + b2 := by omega
  have hm : (x3 + 1) % 10 = x3 + 1 := Nat.mod_eq_of_lt (by omega)
  have hd : (x3 + b3) / 10 = 0 := by omega
  omega

private theorem fourth_from_seventeen
    (x3 x4 b2 b3 : Nat) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1)
    (he2 : x3 = (17 + 1) % 10 + (17 + b2) % 10)
    (he3 : x4 = (x3 + 1) % 10 + 6 + (x3 + b3) / 10)
    (hlo4 : 14 ≤ x4) : x4 = 14 := by
  have hm2 := window (17 + b2) (by omega) (by omega)
  have hc : (17 + 1) % 10 = 8 := rfl
  have hx3 : x3 = 15 + b2 := by omega
  have hm := window (x3 + 1) (by omega) (by omega)
  have hd : (x3 + b3) / 10 = 1 := by omega
  omega

private theorem fourth_from_eighteen
    (x3 x4 b2 b3 : Nat) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1)
    (he2 : x3 = (18 + 1) % 10 + (18 + b2) % 10)
    (he3 : x4 = (x3 + 1) % 10 + 6 + (x3 + b3) / 10) :
    x4 = 15 ∨ x4 = 16 := by
  have hm2 := window (18 + b2) (by omega) (by omega)
  have hc : (18 + 1) % 10 = 9 := rfl
  have hx3 : x3 = 17 + b2 := by omega
  have hm := window (x3 + 1) (by omega) (by omega)
  have hd : (x3 + b3) / 10 = 1 := by omega
  omega

private theorem initial_support
    (x0 x1 x2 b0 b1 : Nat)
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hx1 : x1 ≤ 18)
    (he0 : x1 = 2 * x0 + b0)
    (he1 : x2 = (x1 + 1) % 10 + 8 + (x1 + b1) / 10)
    (hs : x2 = 13 ∨ x2 = 17 ∨ x2 = 18) :
    x0 = 2 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9 := by
  by_cases hsmall : x1 ≤ 8
  · have hm : (x1 + 1) % 10 = x1 + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hd : (x1 + b1) / 10 = 0 := by omega
    omega
  · by_cases h9 : x1 = 9
    · have hm : (x1 + 1) % 10 = 0 := by simp only [h9]
      have hd : (x1 + b1) / 10 ≤ 1 := by omega
      omega
    · have hm := window (x1 + 1) (by omega) (by omega)
      have hd : (x1 + b1) / 10 = 1 := by omega
      omega

private theorem final_bound
    (x4 x5 x6 b4 b5 : Nat) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (hs : x4 = 14 ∨ x4 = 15 ∨ x4 = 16)
    (he4 : x5 = (x4 + 1) % 10 + (x4 + b4) % 10)
    (hc5 : 10 ≤ x5 + b5)
    (he5 : x6 = x5 % 10 + (x5 + b5) % 10) :
    x6 ≤ 9 := by
  have hm41 := window (x4 + 1) (by omega) (by omega)
  have hm42 := window (x4 + b4) (by omega) (by omega)
  have hrow5 : x5 + 19 = 2 * x4 + b4 := by omega
  have hx5lo : 9 ≤ x5 := by omega
  have hx5hi : x5 ≤ 14 := by omega
  by_cases h9 : x5 = 9
  · have hb5one : b5 = 1 := by omega
    have hx6 : x6 = 9 := by simpa only [h9, hb5one] using he5
    omega
  · have hm0 := window x5 (by omega) (by omega)
    have hm1 := window (x5 + b5) (by omega) (by omega)
    omega

theorem six_recurrence_support
    (x0 x1 x2 x3 x4 x5 x6 b0 b1 b2 b3 b4 b5 : Nat)
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1)
    (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (_hx0 : x0 ≤ 18) (hx1 : x1 ≤ 18) (hx2 : x2 ≤ 18)
    (_hx3 : x3 ≤ 18) (hx4 : x4 ≤ 18) (_hx5 : x5 ≤ 18)
    (_hx6 : x6 ≤ 18)
    (_hc0 : x0 + b0 < 10)
    (he0 : x1 = 2 * x0 + b0)
    (he1 : x2 = (x1 + 1) % 10 + 8 + (x1 + b1) / 10)
    (hc2 : 10 ≤ x2 + b2)
    (he2 : x3 = (x2 + 1) % 10 + (x2 + b2) % 10)
    (he3 : x4 = (x3 + 1) % 10 + 6 + (x3 + b3) / 10)
    (hc4 : 10 ≤ x4 + b4)
    (he4 : x5 = (x4 + 1) % 10 + (x4 + b4) % 10)
    (hc5 : 10 ≤ x5 + b5)
    (he5 : x6 = x5 % 10 + (x5 + b5) % 10)
    :
    (x0 = 2 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9) ∧
    (x2 = 13 ∨ x2 = 17 ∨ x2 = 18) ∧
    (x4 = 14 ∨ x4 = 15 ∨ x4 = 16) ∧
    x6 ≤ 9 := by
  have hlo4 := low_fourth x4 x5 b4 b5 hx4 hb4 hb5 hc4 he4 hc5
  have second :=
    middle_support x2 x3 x4 b2 b3 hx2 hb2 hb3 hc2 he2 he3 hlo4
  have initial :=
    initial_support x0 x1 x2 b0 b1 hb0 hb1 hx1 he0 he1 second
  have fourth : x4 = 14 ∨ x4 = 15 ∨ x4 = 16 := by
    rcases second with h13 | h17 | h18
    · rcases fourth_from_thirteen x3 x4 b2 b3 hb2 hb3
        (by simpa only [h13] using he2) he3 with h14 | h15
      · exact Or.inl h14
      · exact Or.inr (Or.inl h15)
    · exact Or.inl (fourth_from_seventeen x3 x4 b2 b3 hb2 hb3
        (by simpa only [h17] using he2) he3 hlo4)
    · rcases fourth_from_eighteen x3 x4 b2 b3 hb2 hb3
        (by simpa only [h18] using he2) he3 with h15 | h16
      · exact Or.inr (Or.inl h15)
      · exact Or.inr (Or.inr h16)
  exact ⟨initial, second, fourth,
    final_bound x4 x5 x6 b4 b5 hb4 hb5 fourth he4 hc5 he5⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport.six_recurrence_support

end P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport
