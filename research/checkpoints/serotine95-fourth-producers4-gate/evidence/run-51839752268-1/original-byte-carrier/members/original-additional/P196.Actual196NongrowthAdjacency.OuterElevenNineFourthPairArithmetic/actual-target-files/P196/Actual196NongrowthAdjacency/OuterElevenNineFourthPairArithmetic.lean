import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
Performance alternative for the SAME unaccepted public theorem.
Arithmetic helpers have small explicit contexts. The public statement,
current native run and complete imported audit are preserved.
No finite enumeration or extra hypothesis is introduced.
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

private theorem row2_from_two_or_six
    (x0 x1 x2 b0 b1 : Nat)
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1)
    (he0 : x1 = 2 * x0 + b0)
    (he1 : x2 = (x1 + 1) % 10 + 8 + (x1 + b1) / 10)
    (hs : x2 = 13 ∨ x2 = 17 ∨ x2 = 18)
    (hstart : x0 = 2 ∨ x0 = 6) : x2 = 13 := by
  rcases hstart with h2 | h6
  · have hx1 : x1 = 4 + b0 := by omega
    have hm : (x1 + 1) % 10 = x1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hd : (x1 + b1) / 10 = 0 := by omega
    omega
  · have hx1 : x1 = 12 + b0 := by omega
    have hm := window (x1 + 1) (by omega) (by omega)
    have hd : (x1 + b1) / 10 = 1 := by omega
    omega

private theorem row2_from_four_or_eight
    (x0 x1 x2 b0 b1 : Nat)
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1)
    (he0 : x1 = 2 * x0 + b0)
    (he1 : x2 = (x1 + 1) % 10 + 8 + (x1 + b1) / 10)
    (hs : x2 = 13 ∨ x2 = 17 ∨ x2 = 18)
    (hstart : x0 = 4 ∨ x0 = 8) : x2 = 17 := by
  rcases hstart with h4 | h8
  · have hx1 : x1 = 8 := by
      apply Decidable.byContradiction
      intro h
      have hn : x1 = 9 := by omega
      have hm : (x1 + 1) % 10 = 0 := by simp only [hn]
      have hd : (x1 + b1) / 10 ≤ 1 := by omega
      omega
    have hm : (x1 + 1) % 10 = 9 := by simp only [hx1]
    have hd : (x1 + b1) / 10 = 0 := by omega
    omega
  · have hx1 : x1 = 16 + b0 := by omega
    have hm := window (x1 + 1) (by omega) (by omega)
    have hd : (x1 + b1) / 10 = 1 := by omega
    omega

private theorem sixth_from_fourteen
    (x5 x6 b4 b5 : Nat) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (he4 : x5 = (14 + 1) % 10 + (14 + b4) % 10)
    (hc5 : 10 ≤ x5 + b5)
    (he5 : x6 = x5 % 10 + (x5 + b5) % 10)
    (hend : x6 = 4 ∨ x6 = 5 ∨ x6 = 6 ∨ x6 = 7 ∨ x6 = 9) :
    x6 = 9 := by
  have hm4 := window (14 + b4) (by omega) (by omega)
  have hc : (14 + 1) % 10 = 5 := rfl
  have hx5 : x5 = 9 + b4 := by omega
  have hb : b4 = 0 ∨ b4 = 1 := by omega
  rcases hb with hzero | hone
  · have hx : x5 = 9 := by omega
    have hb5one : b5 = 1 := by omega
    simpa only [hx, hb5one] using he5
  · have hx : x5 = 10 := by omega
    have hm0 : x5 % 10 = 0 := by simp only [hx]
    have hm := window (x5 + b5) (by omega) (by omega)
    omega

private theorem sixth_from_fifteen
    (x5 x6 b4 b5 : Nat) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (he4 : x5 = (15 + 1) % 10 + (15 + b4) % 10)
    (he5 : x6 = x5 % 10 + (x5 + b5) % 10)
    (hend : x6 = 4 ∨ x6 = 5 ∨ x6 = 6 ∨ x6 = 7 ∨ x6 = 9) :
    x6 = 4 ∨ x6 = 5 := by
  have hm4 := window (15 + b4) (by omega) (by omega)
  have hc : (15 + 1) % 10 = 6 := rfl
  have hx5 : x5 = 11 + b4 := by omega
  have hm0 := window x5 (by omega) (by omega)
  have hm1 := window (x5 + b5) (by omega) (by omega)
  omega

theorem fourth_coordinate_pair_of_six_recurrences
    (x0 x1 x2 x3 x4 x5 x6 b0 b1 b2 b3 b4 b5 : Nat)
    (hb0 : b0 ≤ 1) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1)
    (hb3 : b3 ≤ 1) (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (_hx0 : x0 ≤ 18) (_hx1 : x1 ≤ 18) (hx2 : x2 ≤ 18)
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
    (hstart : x0 = 2 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9)
    (hend : x6 = 4 ∨ x6 = 5 ∨ x6 = 6 ∨ x6 = 7 ∨ x6 = 9) :
    ((x0 = 2 ∨ x0 = 6) ∧ (x6 = 4 ∨ x6 = 5 ∨ x6 = 9)) ∨
    ((x0 = 4 ∨ x0 = 8) ∧ x6 = 9) ∨
    (x0 = 9 ∧ (x6 = 4 ∨ x6 = 5 ∨ x6 = 6 ∨ x6 = 7 ∨ x6 = 9)) := by
  have hlo4 := low_fourth x4 x5 b4 b5 hx4 hb4 hb5 hc4 he4 hc5
  have hmid := middle_support x2 x3 x4 b2 b3 hx2 hb2 hb3 hc2 he2 he3 hlo4
  have end13 (h : x2 = 13) : x6 = 4 ∨ x6 = 5 ∨ x6 = 9 := by
    have hm := fourth_from_thirteen x3 x4 b2 b3 hb2 hb3
      (by simpa only [h] using he2) he3
    rcases hm with h14 | h15
    · exact Or.inr (Or.inr (sixth_from_fourteen x5 x6 b4 b5 hb4 hb5
        (by simpa only [h14] using he4) hc5 he5 hend))
    · rcases sixth_from_fifteen x5 x6 b4 b5 hb4 hb5
        (by simpa only [h15] using he4) he5 hend with h4 | h5
      · exact Or.inl h4
      · exact Or.inr (Or.inl h5)
  have end17 (h : x2 = 17) : x6 = 9 := by
    have h14 := fourth_from_seventeen x3 x4 b2 b3 hb2 hb3
      (by simpa only [h] using he2) he3 hlo4
    exact sixth_from_fourteen x5 x6 b4 b5 hb4 hb5
      (by simpa only [h14] using he4) hc5 he5 hend
  rcases hstart with h2 | h4 | h6 | h8 | h9
  · exact Or.inl ⟨Or.inl h2, end13
      (row2_from_two_or_six x0 x1 x2 b0 b1 hb0 hb1 he0 he1 hmid (Or.inl h2))⟩
  · exact Or.inr (Or.inl ⟨Or.inl h4, end17
      (row2_from_four_or_eight x0 x1 x2 b0 b1 hb0 hb1 he0 he1 hmid (Or.inl h4))⟩)
  · exact Or.inl ⟨Or.inr h6, end13
      (row2_from_two_or_six x0 x1 x2 b0 b1 hb0 hb1 he0 he1 hmid (Or.inr h6))⟩
  · exact Or.inr (Or.inl ⟨Or.inr h8, end17
      (row2_from_four_or_eight x0 x1 x2 b0 b1 hb0 hb1 he0 he1 hmid (Or.inr h8))⟩)
  · exact Or.inr (Or.inr ⟨h9, hend⟩)

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic.fourth_coordinate_pair_of_six_recurrences

end P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic
