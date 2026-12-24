import P196.K1Finite.OrdinaryCentreReturns

/-! Exact imported contracts for the original ordinary-return scan, its
full-row interpretation, and all-positive period classification. The even
overflow conjunct is deliberately present in all eight concrete endpoints. -/

open K1Twist

example (L : Lat) (t f d k : Nat) :
    (t, k) ∈ ordRet (L.scan t f d (L.G t d)) ↔
      d ≤ k ∧ k < d + f ∧ L.G t k % 2 = 0 ∧
        L.ordMis t k (L.G t k / 2) = 0 :=
  ordRet_scan_iff L t f d k

example (L : Lat) (t d s : Nat) (hm : 0 < L.m)
    (hsource : (L.row t).length = L.m)
    (htarget : (L.row (t + d)).length = L.m) :
    L.ordMis t d s = 0 ↔
      ∀ j, j < L.m →
        (L.row (t + d)).getD ((j + s) % L.m) 0 = (L.row t).getD j 0 :=
  ordMis_zero_iff_pointwise L t d s hm hsource htarget

example (t d : Nat) (hd : 1 ≤ d) :
    (lat_rec0.G t d % 2 = 0 ∧
      lat_rec0.ordMis t d (lat_rec0.G t d / 2) = 0) ↔ d % 80 = 0 :=
  rec0_ordinary_centre_return_iff t d hd

example (t d : Nat) (hd : 1 ≤ d) :
    (lat_rec1.G t d % 2 = 0 ∧
      lat_rec1.ordMis t d (lat_rec1.G t d / 2) = 0) ↔ d % 80 = 0 :=
  rec1_ordinary_centre_return_iff t d hd

example (t d : Nat) (hd : 1 ≤ d) :
    (lat_rec2.G t d % 2 = 0 ∧
      lat_rec2.ordMis t d (lat_rec2.G t d / 2) = 0) ↔ d % 192 = 0 :=
  rec2_ordinary_centre_return_iff t d hd

example (t d : Nat) (hd : 1 ≤ d) :
    (lat_p12m9.G t d % 2 = 0 ∧
      lat_p12m9.ordMis t d (lat_p12m9.G t d / 2) = 0) ↔ d % 72 = 0 :=
  p12m9_ordinary_centre_return_iff t d hd

example (n t d : Nat) (hd : 1 ≤ d) :
    (lat_rec0.G t d % 2 = 0 ∧ ∀ j, j < lat_rec0.m →
      (lat_rec0.row (t + d)).getD
          ((j + ((n + lat_rec0.G t d + 1) / 2 - (n + 1) / 2)) % lat_rec0.m) 0 =
        (lat_rec0.row t).getD j 0) ↔ d % 80 = 0 :=
  rec0_pointwise_ordinary_centre_return_iff n t d hd

example (n t d : Nat) (hd : 1 ≤ d) :
    (lat_rec1.G t d % 2 = 0 ∧ ∀ j, j < lat_rec1.m →
      (lat_rec1.row (t + d)).getD
          ((j + ((n + lat_rec1.G t d + 1) / 2 - (n + 1) / 2)) % lat_rec1.m) 0 =
        (lat_rec1.row t).getD j 0) ↔ d % 80 = 0 :=
  rec1_pointwise_ordinary_centre_return_iff n t d hd

example (n t d : Nat) (hd : 1 ≤ d) :
    (lat_rec2.G t d % 2 = 0 ∧ ∀ j, j < lat_rec2.m →
      (lat_rec2.row (t + d)).getD
          ((j + ((n + lat_rec2.G t d + 1) / 2 - (n + 1) / 2)) % lat_rec2.m) 0 =
        (lat_rec2.row t).getD j 0) ↔ d % 192 = 0 :=
  rec2_pointwise_ordinary_centre_return_iff n t d hd

example (n t d : Nat) (hd : 1 ≤ d) :
    (lat_p12m9.G t d % 2 = 0 ∧ ∀ j, j < lat_p12m9.m →
      (lat_p12m9.row (t + d)).getD
          ((j + ((n + lat_p12m9.G t d + 1) / 2 - (n + 1) / 2)) % lat_p12m9.m) 0 =
        (lat_p12m9.row t).getD j 0) ↔ d % 72 = 0 :=
  p12m9_pointwise_ordinary_centre_return_iff n t d hd

#print axioms K1Twist.ordRet_scan_iff
#print axioms K1Twist.ordMis_zero_iff_pointwise
#print axioms K1Twist.rec0_ordinary_centre_return_iff
#print axioms K1Twist.rec1_ordinary_centre_return_iff
#print axioms K1Twist.rec2_ordinary_centre_return_iff
#print axioms K1Twist.p12m9_ordinary_centre_return_iff
#print axioms K1Twist.rec0_pointwise_ordinary_centre_return_iff
#print axioms K1Twist.rec1_pointwise_ordinary_centre_return_iff
#print axioms K1Twist.rec2_pointwise_ordinary_centre_return_iff
#print axioms K1Twist.p12m9_pointwise_ordinary_centre_return_iff
