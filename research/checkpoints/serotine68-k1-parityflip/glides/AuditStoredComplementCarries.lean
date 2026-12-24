import P196.K1Finite.StoredComplementCarries

open K1Twist

/-! Exact stored-row contracts, with the three certificate conjuncts fully
exposed and the original spatial/time dimensions made literal. -/

example : ∀ (t : Nat), ∃ j, j < 20 ∧ (lat_rec0.row t).getD j 0 ≠ 9 :=
  @K1Twist.rec0_row_reset

example : ∀ (t : Nat), ∃ j, j < 20 ∧ (lat_rec1.row t).getD j 0 ≠ 9 :=
  @K1Twist.rec1_row_reset

example : ∀ (t : Nat), ∃ j, j < 48 ∧ (lat_rec2.row t).getD j 0 ≠ 9 :=
  @K1Twist.rec2_row_reset

example : ∀ (t : Nat), ∃ j, j < 9 ∧ (lat_p12m9.row t).getD j 0 ≠ 9 :=
  @K1Twist.p12m9_row_reset

example : ∀ (d : Nat) (_hd : d % 2 = 0),
    ∀ i, i < 8 → lat_rec0.g.getD i 0 = lat_rec0.g.getD ((i + d) % 8) 0 :=
  @K1Twist.rec0_even_advance_preserves_overflow

example : ∀ (d : Nat) (_hd : d % 2 = 0),
    ∀ i, i < 8 → lat_rec1.g.getD i 0 = lat_rec1.g.getD ((i + d) % 8) 0 :=
  @K1Twist.rec1_even_advance_preserves_overflow

example : ∀ (n t d : Nat) (_hd : 1 ≤ d),
    ((∀ j, j < 20 →
        (lat_rec0.row (t + d)).getD
            ((j + ((n + lat_rec0.G t d + 1) / 2 - (n + 1) / 2)) % 20) 0 +
          (lat_rec0.row t).getD j 0 = 18) ∧
      (∀ j, j < 20 →
        twoPassCarry (lat_rec0.row t) j +
          twoPassCarry (lat_rec0.row (t + d))
            ((j + ((n + lat_rec0.G t d + 1) / 2 - (n + 1) / 2)) % 20) = 1) ∧
      (∀ i, i < 8 →
        lat_rec0.g.getD i 0 = lat_rec0.g.getD ((i + d) % 8) 0)) ↔
      (n % 2 = 0 ∧ d % 80 = 18) ∨ (n % 2 = 1 ∧ d % 80 = 62) :=
  @K1Twist.rec0_centre_steadyComplement_all_d_iff

example : ∀ (n t d : Nat) (_hd : 1 ≤ d),
    ((∀ j, j < 20 →
        (lat_rec1.row (t + d)).getD
            ((j + ((n + lat_rec1.G t d + 1) / 2 - (n + 1) / 2)) % 20) 0 +
          (lat_rec1.row t).getD j 0 = 18) ∧
      (∀ j, j < 20 →
        twoPassCarry (lat_rec1.row t) j +
          twoPassCarry (lat_rec1.row (t + d))
            ((j + ((n + lat_rec1.G t d + 1) / 2 - (n + 1) / 2)) % 20) = 1) ∧
      (∀ i, i < 8 →
        lat_rec1.g.getD i 0 = lat_rec1.g.getD ((i + d) % 8) 0)) ↔
      (n % 2 = 0 ∧ d % 80 = 18) ∨ (n % 2 = 1 ∧ d % 80 = 62) :=
  @K1Twist.rec1_centre_steadyComplement_all_d_iff

example : ∀ (n t d : Nat) (_hd : 1 ≤ d),
    ¬ ((∀ j, j < 48 →
        (lat_rec2.row (t + d)).getD
            ((j + ((n + lat_rec2.G t d + 1) / 2 - (n + 1) / 2)) % 48) 0 +
          (lat_rec2.row t).getD j 0 = 18) ∧
      (∀ j, j < 48 →
        twoPassCarry (lat_rec2.row t) j +
          twoPassCarry (lat_rec2.row (t + d))
            ((j + ((n + lat_rec2.G t d + 1) / 2 - (n + 1) / 2)) % 48) = 1) ∧
      (∀ i, i < 8 →
        lat_rec2.g.getD i 0 = lat_rec2.g.getD ((i + d) % 8) 0)) :=
  @K1Twist.rec2_no_centre_steadyComplement_all_d

example : ∀ (n t d : Nat) (_hd : 1 ≤ d),
    ¬ ((∀ j, j < 9 →
        (lat_p12m9.row (t + d)).getD
            ((j + ((n + lat_p12m9.G t d + 1) / 2 - (n + 1) / 2)) % 9) 0 +
          (lat_p12m9.row t).getD j 0 = 18) ∧
      (∀ j, j < 9 →
        twoPassCarry (lat_p12m9.row t) j +
          twoPassCarry (lat_p12m9.row (t + d))
            ((j + ((n + lat_p12m9.G t d + 1) / 2 - (n + 1) / 2)) % 9) = 1) ∧
      (∀ i, i < 12 →
        lat_p12m9.g.getD i 0 = lat_p12m9.g.getD ((i + d) % 12) 0)) :=
  @K1Twist.p12m9_no_centre_steadyComplement_all_d

#print axioms K1Twist.rec0_row_reset
#print axioms K1Twist.rec1_row_reset
#print axioms K1Twist.rec2_row_reset
#print axioms K1Twist.p12m9_row_reset
#print axioms K1Twist.rec0_even_advance_preserves_overflow
#print axioms K1Twist.rec1_even_advance_preserves_overflow
#print axioms K1Twist.rec0_centre_steadyComplement_all_d_iff
#print axioms K1Twist.rec1_centre_steadyComplement_all_d_iff
#print axioms K1Twist.rec2_no_centre_steadyComplement_all_d
#print axioms K1Twist.p12m9_no_centre_steadyComplement_all_d
