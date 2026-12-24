import P196.K1Finite.IndependentComplementGlides

/-! Exact-type audit of every original phase and column in the independent
coefficient/carry glide predicates. The last example audits an existing
helper's visibility change; it introduces no new mathematical result. -/

open K1Twist

example (d s : Nat) :
    (∀ t, t < lat_rec0.p → ∀ j, j < lat_rec0.m →
      (lat_rec0.row (t + d)).getD ((j + s) % lat_rec0.m) 0 +
        (lat_rec0.row t).getD j 0 = 18) ↔
      (d % 8 = 2 ∧ s % 20 = 5) ∨ (d % 8 = 6 ∧ s % 20 = 15) :=
  rec0_coefficient_glide_iff d s

example (d s : Nat) :
    (∀ t, t < lat_rec1.p → ∀ j, j < lat_rec1.m →
      (lat_rec1.row (t + d)).getD ((j + s) % lat_rec1.m) 0 +
        (lat_rec1.row t).getD j 0 = 18) ↔
      (d % 8 = 2 ∧ s % 20 = 5) ∨ (d % 8 = 6 ∧ s % 20 = 15) :=
  rec1_coefficient_glide_iff d s

example (d s : Nat) :
    (∀ t, t < lat_rec2.p → ∀ j, j < lat_rec2.m →
      (lat_rec2.row (t + d)).getD ((j + s) % lat_rec2.m) 0 +
        (lat_rec2.row t).getD j 0 = 18) ↔
      d % 8 = 4 ∧ s % 48 = 24 :=
  rec2_coefficient_glide_iff d s

example (d s : Nat) :
    ¬ (∀ t, t < lat_p12m9.p → ∀ j, j < lat_p12m9.m →
      (lat_p12m9.row (t + d)).getD ((j + s) % lat_p12m9.m) 0 +
        (lat_p12m9.row t).getD j 0 = 18) :=
  p12m9_no_coefficient_glide d s

example (d s : Nat) :
    (∀ t, t < lat_rec0.p → ∀ j, j < lat_rec0.m →
      ((lat_rec0.row (t + d)).getD ((j + s) % lat_rec0.m) 0 +
        (lat_rec0.row t).getD j 0 = 18) ∧
      (twoPassCarry (lat_rec0.row t) j +
        twoPassCarry (lat_rec0.row (t + d)) ((j + s) % lat_rec0.m) = 1)) ↔
      (d % 8 = 2 ∧ s % 20 = 5) ∨ (d % 8 = 6 ∧ s % 20 = 15) :=
  rec0_coefficient_carry_glide_iff d s

example (d s : Nat) :
    (∀ t, t < lat_rec1.p → ∀ j, j < lat_rec1.m →
      ((lat_rec1.row (t + d)).getD ((j + s) % lat_rec1.m) 0 +
        (lat_rec1.row t).getD j 0 = 18) ∧
      (twoPassCarry (lat_rec1.row t) j +
        twoPassCarry (lat_rec1.row (t + d)) ((j + s) % lat_rec1.m) = 1)) ↔
      (d % 8 = 2 ∧ s % 20 = 5) ∨ (d % 8 = 6 ∧ s % 20 = 15) :=
  rec1_coefficient_carry_glide_iff d s

example (d s : Nat) :
    (∀ t, t < lat_rec2.p → ∀ j, j < lat_rec2.m →
      ((lat_rec2.row (t + d)).getD ((j + s) % lat_rec2.m) 0 +
        (lat_rec2.row t).getD j 0 = 18) ∧
      (twoPassCarry (lat_rec2.row t) j +
        twoPassCarry (lat_rec2.row (t + d)) ((j + s) % lat_rec2.m) = 1)) ↔
      d % 8 = 4 ∧ s % 48 = 24 :=
  rec2_coefficient_carry_glide_iff d s

example (d s : Nat) :
    ¬ (∀ t, t < lat_p12m9.p → ∀ j, j < lat_p12m9.m →
      ((lat_p12m9.row (t + d)).getD ((j + s) % lat_p12m9.m) 0 +
        (lat_p12m9.row t).getD j 0 = 18) ∧
      (twoPassCarry (lat_p12m9.row t) j +
        twoPassCarry (lat_p12m9.row (t + d)) ((j + s) % lat_p12m9.m) = 1)) :=
  p12m9_no_coefficient_carry_glide d s

example (L : Lat) (hp : 0 < L.p) (hm : 0 < L.m)
    (hW : L.W.length = L.p) (hrows : ∀ r ∈ L.W, r.length = L.m)
    (hb : ∀ r ∈ L.W, ∀ x ∈ r, x ≤ 18)
    (hr : ∀ t, ∃ j, j < L.m ∧ (L.row t).getD j 0 ≠ 9)
    (t d s : Nat)
    (hcoeff : ∀ j, j < L.m →
      (L.row (t + d)).getD ((j + s) % L.m) 0 + (L.row t).getD j 0 = 18)
    (hclock : ∀ i, i < L.p → L.g.getD i 0 = L.g.getD ((i + d) % L.p) 0) :
    (∀ j, j < L.m →
      (L.row (t + d)).getD ((j + s) % L.m) 0 + (L.row t).getD j 0 = 18) ∧
    (∀ j, j < L.m →
      twoPassCarry (L.row t) j + twoPassCarry (L.row (t + d)) ((j + s) % L.m) = 1) ∧
    (∀ i, i < L.p → L.g.getD i 0 = L.g.getD ((i + d) % L.p) 0) :=
  steadyComplement_of_coefficients L hp hm hW hrows hb hr t d s hcoeff hclock

#print axioms K1Twist.rec0_coefficient_glide_iff
#print axioms K1Twist.rec1_coefficient_glide_iff
#print axioms K1Twist.rec2_coefficient_glide_iff
#print axioms K1Twist.p12m9_no_coefficient_glide
#print axioms K1Twist.rec0_coefficient_carry_glide_iff
#print axioms K1Twist.rec1_coefficient_carry_glide_iff
#print axioms K1Twist.rec2_coefficient_carry_glide_iff
#print axioms K1Twist.p12m9_no_coefficient_carry_glide
#print axioms K1Twist.steadyComplement_of_coefficients

