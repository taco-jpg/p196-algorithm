import P196.K1Finite.ParityFlipRows

open K1Twist

/-! Explicit endpoint contracts. Proof binders unused inside their dependent
function types are intentionally underscore-prefixed; no linter is disabled. -/

example : ∀ (A B : List Nat),
    cntC A B = 0 ↔
      ∀ i, i < A.length → i < B.length → A.getD i 0 + B.getD i 0 = 18 :=
  @K1Twist.cntC_zero_iff_common_prefix

example : ∀ (A B : List Nat) (_hAB : A.length ≤ B.length),
    cntC A B = 0 ↔
      ∀ i, i < A.length → A.getD i 0 + B.getD i 0 = 18 :=
  @K1Twist.cntC_zero_iff_left_prefix

example : ∀ (w : List Nat) (m s j : Nat)
    (_hw : w.length = m) (_hm : 0 < m) (_hj : j < m),
    ((w ++ w).drop (s % m)).getD j 0 = w.getD ((j + s) % m) 0 :=
  @K1Twist.double_drop_getD_eq_mod

example : ∀ (L : Lat) (t d s : Nat) (_hm : 0 < L.m)
    (_hsource : (L.row t).length = L.m)
    (_htarget : (L.row (t + d)).length = L.m),
    L.mis t d s = 0 ↔
      ∀ j, j < L.m →
        (L.row (t + d)).getD ((j + s) % L.m) 0 +
          (L.row t).getD j 0 = 18 :=
  @K1Twist.mis_zero_iff_pointwise

example : ∀ (L : Lat) (t d e : Nat) (_hm : 0 < L.m)
    (_hsource : (L.row t).length = L.m)
    (_htarget : (L.row (t + d)).length = L.m),
    (L.G t d % 2 = 1 ∧ L.mis t d ((L.G t d + 1 - e) / 2) = 0) ↔
      L.G t d % 2 = 1 ∧
        ∀ j, j < L.m →
          (L.row (t + d)).getD ((j + (L.G t d + 1 - e) / 2) % L.m) 0 +
            (L.row t).getD j 0 = 18 :=
  @K1Twist.oddComplement_iff_pointwise

example : ∀ (L : Lat) (_hp : 0 < L.p)
    (_hW : L.W.length = L.p) (_hrows : ∀ r ∈ L.W, r.length = L.m) (t : Nat),
    (L.row t).length = L.m :=
  @K1Twist.row_length_of_shape

example : ∀ (t d e : Nat) (_hd : 1 ≤ d) (_he : e ≤ 1),
    (lat_rec0.G t d % 2 = 1 ∧
      ∀ j, j < 20 →
        (lat_rec0.row (t + d)).getD
            ((j + (lat_rec0.G t d + 1 - e) / 2) % 20) 0 +
          (lat_rec0.row t).getD j 0 = 18) ↔
      (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62) :=
  @K1Twist.rec0_pointwise_oddComplement_all_d_iff

example : ∀ (t d e : Nat) (_hd : 1 ≤ d) (_he : e ≤ 1),
    (lat_rec1.G t d % 2 = 1 ∧
      ∀ j, j < 20 →
        (lat_rec1.row (t + d)).getD
            ((j + (lat_rec1.G t d + 1 - e) / 2) % 20) 0 +
          (lat_rec1.row t).getD j 0 = 18) ↔
      (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62) :=
  @K1Twist.rec1_pointwise_oddComplement_all_d_iff

example : ∀ (t d e : Nat) (_hd : 1 ≤ d) (_he : e ≤ 1),
    ¬ (lat_rec2.G t d % 2 = 1 ∧
      ∀ j, j < 48 →
        (lat_rec2.row (t + d)).getD
            ((j + (lat_rec2.G t d + 1 - e) / 2) % 48) 0 +
          (lat_rec2.row t).getD j 0 = 18) :=
  @K1Twist.rec2_no_pointwise_oddComplement_all_d

example : ∀ (t d e : Nat) (_hd : 1 ≤ d) (_he : e ≤ 1),
    ¬ (lat_p12m9.G t d % 2 = 1 ∧
      ∀ j, j < 9 →
        (lat_p12m9.row (t + d)).getD
            ((j + (lat_p12m9.G t d + 1 - e) / 2) % 9) 0 +
          (lat_p12m9.row t).getD j 0 = 18) :=
  @K1Twist.p12m9_no_pointwise_oddComplement_all_d

#print axioms K1Twist.cntC_zero_iff_common_prefix
#print axioms K1Twist.cntC_zero_iff_left_prefix
#print axioms K1Twist.double_drop_getD_eq_mod
#print axioms K1Twist.mis_zero_iff_pointwise
#print axioms K1Twist.oddComplement_iff_pointwise
#print axioms K1Twist.row_length_of_shape
#print axioms K1Twist.rec0_pointwise_oddComplement_all_d_iff
#print axioms K1Twist.rec1_pointwise_oddComplement_all_d_iff
#print axioms K1Twist.rec2_no_pointwise_oddComplement_all_d
#print axioms K1Twist.p12m9_no_pointwise_oddComplement_all_d
