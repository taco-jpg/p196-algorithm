import P196.K1Finite.ParityFlipClassification

open K1Twist

example (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    (lat_rec0.G t d % 2 = 1 ∧
      lat_rec0.mis t d ((lat_rec0.G t d + 1 - e) / 2) = 0) ↔
      (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62) :=
  rec0_oddComplement_all_d_iff t d e hd he

example (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    (lat_rec1.G t d % 2 = 1 ∧
      lat_rec1.mis t d ((lat_rec1.G t d + 1 - e) / 2) = 0) ↔
      (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62) :=
  rec1_oddComplement_all_d_iff t d e hd he

example (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    ¬ (lat_rec2.G t d % 2 = 1 ∧
      lat_rec2.mis t d ((lat_rec2.G t d + 1 - e) / 2) = 0) :=
  rec2_no_oddComplement_all_d t d e hd he

example (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    ¬ (lat_p12m9.G t d % 2 = 1 ∧
      lat_p12m9.mis t d ((lat_p12m9.G t d + 1 - e) / 2) = 0) :=
  p12m9_no_oddComplement_all_d t d e hd he

example (t a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : lat_rec0.G t a % 2 = 1 ∧
      lat_rec0.mis t a ((lat_rec0.G t a + 1) / 2) = 0)
    (h2 : lat_rec0.G (t+a) b % 2 = 1 ∧
      lat_rec0.mis (t+a) b (lat_rec0.G (t+a) b / 2) = 0) :
    (a + b) % 80 = 0 ∧ 80 ≤ a + b := by
  apply rec0_two_stage_lower_bound t a b ha hb
  · exact h1
  · simpa only [OddComplement, Nat.add_sub_cancel] using h2

example (t a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : lat_rec1.G t a % 2 = 1 ∧
      lat_rec1.mis t a ((lat_rec1.G t a + 1) / 2) = 0)
    (h2 : lat_rec1.G (t+a) b % 2 = 1 ∧
      lat_rec1.mis (t+a) b (lat_rec1.G (t+a) b / 2) = 0) :
    (a + b) % 80 = 0 ∧ 80 ≤ a + b := by
  apply rec1_two_stage_lower_bound t a b ha hb
  · exact h1
  · simpa only [OddComplement, Nat.add_sub_cancel] using h2

example : ∀ (L : Lat) (_hp : 0 < L.p) (c : Nat)
    (_hLc : L.L = L.p * c) (_hLpos : 0 < L.L)
    (_hG : ∀ t, t < L.p → L.G t L.p = L.S)
    (_hc : (c * L.S) % (2 * L.m) = 0) (t d : Nat) (_hd : 1 ≤ d),
    ∃ d0 X, 1 ≤ d0 ∧ d0 ≤ L.L ∧ d0 = (d - 1) % L.L + 1 ∧
      d % L.L = d0 % L.L ∧ (t + d) % L.p = (t + d0) % L.p ∧
      L.G t d = L.G t d0 + 2 * (L.m * X) :=
  @K1Twist.reduce_positive_remainder

example : ∀ (g m X e : Nat) (_he : e ≤ 1),
    ((g + 2 * (m * X) + 1 - e) / 2) % m =
      ((g + 1 - e) / 2) % m :=
  @K1Twist.half_shift_mod

example : ∀ (L : Lat) (t d d0 X e : Nat) (_he : e ≤ 1)
    (_hrow : (t + d) % L.p = (t + d0) % L.p)
    (_hG : L.G t d = L.G t d0 + 2 * (L.m * X)),
    OddComplement L t d e ↔ OddComplement L t d0 e :=
  @K1Twist.oddComplement_congr

example : ∀ (L : Lat) (_hp : 0 < L.p) (c : Nat)
    (_hLc : L.L = L.p * c) (_hLpos : 0 < L.L)
    (_hG : ∀ t, t < L.p → L.G t L.p = L.S)
    (_hc : (c * L.S) % (2 * L.m) = 0)
    (t d e : Nat) (_hd : 1 ≤ d) (_he : e ≤ 1),
    OddComplement L t d e ↔
      OddComplement L t ((d - 1) % L.L + 1) e :=
  @K1Twist.oddComplement_positive_iff

example : ∀ (L : Lat) (t d s : Nat),
    L.mis (t % L.p) d s = L.mis t d s :=
  @K1Twist.mis_start_mod

example : ∀ (L : Lat) (t d e : Nat),
    OddComplement L (t % L.p) d e ↔ OddComplement L t d e :=
  @K1Twist.oddComplement_start_mod

example : ∀ (L : Lat) (t e f d k : Nat) (_he : e ≤ 1),
    (∃ g s, (t, e, k, g, s) ∈ flipList (L.scan t f d (L.G t d))) ↔
      d ≤ k ∧ k < d + f ∧ L.G t k % 2 = 1 ∧
        L.mis t k ((L.G t k + 1 - e) / 2) = 0 :=
  @K1Twist.flipList_scan_iff

example : ∀ (L : Lat) (t e f d k : Nat)
    (_he : e ≤ 1) (_hlo : d ≤ k) (_hhi : k < d + f),
    (L.G t k % 2 = 1 ∧ L.mis t k ((L.G t k + 1 - e) / 2) = 0) ↔
      ∃ g s, (t, e, k, g, s) ∈ flipList (L.scan t f d (L.G t d)) :=
  @K1Twist.odd_complement_iff_mem_flipList_scan

example : ∀ (t : Nat),
    OddComplement lat_rec0 t 18 0 ∧
      OddComplement lat_rec0 (t + 18) 62 1 ∧ 18 + 62 = (80 : Nat) :=
  @K1Twist.rec0_two_stage_sharp

example : ∀ (t : Nat),
    OddComplement lat_rec1 t 18 0 ∧
      OddComplement lat_rec1 (t + 18) 62 1 ∧ 18 + 62 = (80 : Nat) :=
  @K1Twist.rec1_two_stage_sharp

#print axioms K1Twist.reduce_positive_remainder
#print axioms K1Twist.half_shift_mod
#print axioms K1Twist.oddComplement_congr
#print axioms K1Twist.oddComplement_positive_iff
#print axioms K1Twist.mis_start_mod
#print axioms K1Twist.oddComplement_start_mod
#print axioms K1Twist.flipList_scan_iff
#print axioms K1Twist.odd_complement_iff_mem_flipList_scan
#print axioms K1Twist.rec0_oddComplement_all_d_iff
#print axioms K1Twist.rec1_oddComplement_all_d_iff
#print axioms K1Twist.rec2_no_oddComplement_all_d
#print axioms K1Twist.p12m9_no_oddComplement_all_d
#print axioms K1Twist.rec0_two_stage_lower_bound
#print axioms K1Twist.rec1_two_stage_lower_bound
#print axioms K1Twist.rec0_two_stage_sharp
#print axioms K1Twist.rec1_two_stage_sharp
