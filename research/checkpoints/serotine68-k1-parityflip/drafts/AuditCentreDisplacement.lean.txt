import P196.K1Finite.CentreDisplacement

open K1Twist

/-! Exact public contracts with all hypotheses explicit and no disabled lint. -/

example : ∀ (n g : Nat),
    (n + g + 1) / 2 - (n + 1) / 2 = (g + 1 - n % 2) / 2 :=
  @K1Twist.centre_displacement_eq

example : ∀ (g e : Nat) (_hg : g % 2 = 0) (_he : e ≤ 1),
    (g + 1 - e) / 2 = g / 2 :=
  @K1Twist.even_centre_shift

example : ∀ (L : Lat) (_hp : 0 < L.p)
    (_heven : ∀ t, t < L.p → ∀ d, 1 ≤ d → L.G t d % 2 = 0 →
      1 ≤ L.mis t d (L.G t d / 2))
    (t d e : Nat) (_hd : 1 ≤ d) (_he : e ≤ 1),
    L.mis t d ((L.G t d + 1 - e) / 2) = 0 ↔
      L.G t d % 2 = 1 ∧ L.mis t d ((L.G t d + 1 - e) / 2) = 0 :=
  @K1Twist.mis_zero_iff_oddComplement_of_even_excluded

example : ∀ (L : Lat) (_hp : 0 < L.p)
    (_hm : 0 < L.m) (_hW : L.W.length = L.p)
    (_hrows : ∀ r ∈ L.W, r.length = L.m)
    (_heven : ∀ t, t < L.p → ∀ d, 1 ≤ d → L.G t d % 2 = 0 →
      1 ≤ L.mis t d (L.G t d / 2))
    (n t d : Nat) (_hd : 1 ≤ d),
    (∀ j, j < L.m →
      (L.row (t + d)).getD
          ((j + ((n + L.G t d + 1) / 2 - (n + 1) / 2)) % L.m) 0 +
        (L.row t).getD j 0 = 18) ↔
      L.G t d % 2 = 1 ∧ L.mis t d ((L.G t d + 1 - n % 2) / 2) = 0 :=
  @K1Twist.pointwise_centre_iff_oddComplement

example : ∀ (n t d : Nat) (_hd : 1 ≤ d),
    (∀ j, j < 20 →
      (lat_rec0.row (t + d)).getD
          ((j + ((n + lat_rec0.G t d + 1) / 2 - (n + 1) / 2)) % 20) 0 +
        (lat_rec0.row t).getD j 0 = 18) ↔
      (n % 2 = 0 ∧ d % 80 = 18) ∨ (n % 2 = 1 ∧ d % 80 = 62) :=
  @K1Twist.rec0_centre_complement_all_d_iff

example : ∀ (n t d : Nat) (_hd : 1 ≤ d),
    (∀ j, j < 20 →
      (lat_rec1.row (t + d)).getD
          ((j + ((n + lat_rec1.G t d + 1) / 2 - (n + 1) / 2)) % 20) 0 +
        (lat_rec1.row t).getD j 0 = 18) ↔
      (n % 2 = 0 ∧ d % 80 = 18) ∨ (n % 2 = 1 ∧ d % 80 = 62) :=
  @K1Twist.rec1_centre_complement_all_d_iff

example : ∀ (n t d : Nat) (_hd : 1 ≤ d),
    ¬ (∀ j, j < 48 →
      (lat_rec2.row (t + d)).getD
          ((j + ((n + lat_rec2.G t d + 1) / 2 - (n + 1) / 2)) % 48) 0 +
        (lat_rec2.row t).getD j 0 = 18) :=
  @K1Twist.rec2_no_centre_complement_all_d

example : ∀ (n t d : Nat) (_hd : 1 ≤ d),
    ¬ (∀ j, j < 9 →
      (lat_p12m9.row (t + d)).getD
          ((j + ((n + lat_p12m9.G t d + 1) / 2 - (n + 1) / 2)) % 9) 0 +
        (lat_p12m9.row t).getD j 0 = 18) :=
  @K1Twist.p12m9_no_centre_complement_all_d

example : ∀ (n t a b : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (_hfirst : ∀ j, j < 20 →
      (lat_rec0.row (t + a)).getD
          ((j + ((n + lat_rec0.G t a + 1) / 2 - (n + 1) / 2)) % 20) 0 +
        (lat_rec0.row t).getD j 0 = 18)
    (_hsecond : ∀ j, j < 20 →
      (lat_rec0.row (t + a + b)).getD
          ((j + ((n + lat_rec0.G t a + lat_rec0.G (t + a) b + 1) / 2 -
            (n + lat_rec0.G t a + 1) / 2)) % 20) 0 +
        (lat_rec0.row (t + a)).getD j 0 = 18),
    (a + b) % 80 = 0 ∧ 80 ≤ a + b :=
  @K1Twist.rec0_centre_two_stage_lower_bound

example : ∀ (n t a b : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (_hfirst : ∀ j, j < 20 →
      (lat_rec1.row (t + a)).getD
          ((j + ((n + lat_rec1.G t a + 1) / 2 - (n + 1) / 2)) % 20) 0 +
        (lat_rec1.row t).getD j 0 = 18)
    (_hsecond : ∀ j, j < 20 →
      (lat_rec1.row (t + a + b)).getD
          ((j + ((n + lat_rec1.G t a + lat_rec1.G (t + a) b + 1) / 2 -
            (n + lat_rec1.G t a + 1) / 2)) % 20) 0 +
        (lat_rec1.row (t + a)).getD j 0 = 18),
    (a + b) % 80 = 0 ∧ 80 ≤ a + b :=
  @K1Twist.rec1_centre_two_stage_lower_bound

#print axioms K1Twist.centre_displacement_eq
#print axioms K1Twist.even_centre_shift
#print axioms K1Twist.mis_zero_iff_oddComplement_of_even_excluded
#print axioms K1Twist.pointwise_centre_iff_oddComplement
#print axioms K1Twist.rec0_centre_complement_all_d_iff
#print axioms K1Twist.rec1_centre_complement_all_d_iff
#print axioms K1Twist.rec2_no_centre_complement_all_d
#print axioms K1Twist.p12m9_no_centre_complement_all_d
#print axioms K1Twist.rec0_centre_two_stage_lower_bound
#print axioms K1Twist.rec1_centre_two_stage_lower_bound
