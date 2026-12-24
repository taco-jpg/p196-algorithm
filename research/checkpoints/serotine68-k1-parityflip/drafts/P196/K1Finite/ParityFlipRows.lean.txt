import Init.Data.List.Nat.TakeDrop
import P196.K1Finite.ParityFlipClassification

/-!
Exact pointwise meaning of the original `K1Twist.Lat.mis` counter.
Both source and target row lengths are retained in the generic theorem.
The concrete consequences use the existing shape and classification proofs.
This supplies coefficient-row semantics only: no physical-centre realization
or steady-carry correspondence is asserted. Pending strict verification.
-/

namespace K1Twist

/-- `cntC` checks exactly the common indexed prefix, including truncation. -/
theorem cntC_zero_iff_common_prefix (A B : List Nat) :
    cntC A B = 0 ↔
      ∀ i, i < A.length → i < B.length → A.getD i 0 + B.getD i 0 = 18 := by
  induction A generalizing B with
  | nil => simp [cntC]
  | cons a A ih =>
      cases B with
      | nil => simp [cntC]
      | cons b B =>
          have hh : cntC (a :: A) (b :: B) = 0 ↔
              a + b = 18 ∧ cntC A B = 0 := by
            by_cases hab : a + b = 18 <;> simp [cntC, hab]
          rw [hh, ih B]
          constructor
          · rintro ⟨hab, htail⟩ i hiA hiB
            cases i with
            | zero => simpa only [List.getD_cons_zero] using hab
            | succ i =>
                simpa only [List.getD_cons_succ] using
                  htail i (by simpa using hiA) (by simpa using hiB)
          · intro h
            constructor
            · simpa only [List.getD_cons_zero] using h 0 (by simp) (by simp)
            · intro i hiA hiB
              simpa only [List.getD_cons_succ] using
                h (i + 1) (by simpa using hiA) (by simpa using hiB)

/-- If the second list covers the first, no source coordinate is omitted. -/
theorem cntC_zero_iff_left_prefix (A B : List Nat) (hAB : A.length ≤ B.length) :
    cntC A B = 0 ↔
      ∀ i, i < A.length → A.getD i 0 + B.getD i 0 = 18 := by
  rw [cntC_zero_iff_common_prefix]
  constructor
  · intro h i hi
    exact h i hi (Nat.lt_of_lt_of_le hi hAB)
  · intro h i hi _
    exact h i hi

/-- Dropping a reduced shift from two copies realizes the original modular
row coordinate throughout one complete row. -/
theorem double_drop_getD_eq_mod (w : List Nat) (m s j : Nat)
    (hw : w.length = m) (hm : 0 < m) (hj : j < m) :
    ((w ++ w).drop (s % m)).getD j 0 = w.getD ((j + s) % m) 0 := by
  have hs : s % m < m := Nat.mod_lt _ hm
  have hmod : (j + s) % m = (s % m + j) % m := by
    rw [Nat.mod_add_mod, Nat.add_comm j s]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  by_cases hlt : s % m + j < m
  · rw [List.getElem?_append_left (by omega), hmod, Nat.mod_eq_of_lt hlt]
  · have hge : m ≤ s % m + j := by omega
    have hrem : s % m + j - m < m := by omega
    rw [List.getElem?_append_right (by omega), hw, hmod,
      Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hrem]

/-- Zero original mismatches iff every original periodic-row coordinate is
coefficient-complemented. Both row dimensions and positive width are explicit. -/
theorem mis_zero_iff_pointwise (L : Lat) (t d s : Nat) (hm : 0 < L.m)
    (hsource : (L.row t).length = L.m)
    (htarget : (L.row (t + d)).length = L.m) :
    L.mis t d s = 0 ↔
      ∀ j, j < L.m →
        (L.row (t + d)).getD ((j + s) % L.m) 0 +
          (L.row t).getD j 0 = 18 := by
  have hcover : (L.row t).length ≤
      (((L.row (t + d)) ++ (L.row (t + d))).drop (s % L.m)).length := by
    have hs : s % L.m < L.m := Nat.mod_lt _ hm
    simp only [List.length_drop, List.length_append, hsource, htarget]
    omega
  unfold Lat.mis
  rw [cntC_zero_iff_left_prefix _ _ hcover]
  constructor
  · intro h j hj
    have hsum := h j (by omega)
    rw [double_drop_getD_eq_mod (L.row (t + d)) L.m s j htarget hm hj] at hsum
    omega
  · intro h j hj
    have hj' : j < L.m := by omega
    have hsum := h j hj'
    rw [double_drop_getD_eq_mod (L.row (t + d)) L.m s j htarget hm hj']
    omega

/-- The existing `OddComplement` predicate has exactly its stated pointwise
coefficient meaning, with the original parity-dependent displacement. -/
theorem oddComplement_iff_pointwise (L : Lat) (t d e : Nat) (hm : 0 < L.m)
    (hsource : (L.row t).length = L.m)
    (htarget : (L.row (t + d)).length = L.m) :
    OddComplement L t d e ↔
      L.G t d % 2 = 1 ∧
        ∀ j, j < L.m →
          (L.row (t + d)).getD ((j + (L.G t d + 1 - e) / 2) % L.m) 0 +
            (L.row t).getD j 0 = 18 := by
  unfold OddComplement
  rw [mis_zero_iff_pointwise L t d ((L.G t d + 1 - e) / 2)
    hm hsource htarget]

/-- Stored table shape supplies every row length at every starting phase. -/
theorem row_length_of_shape (L : Lat) (hp : 0 < L.p)
    (hW : L.W.length = L.p) (hrows : ∀ r ∈ L.W, r.length = L.m) (t : Nat) :
    (L.row t).length = L.m := by
  have hi : t % L.p < L.W.length := by
    rw [hW]
    exact Nat.mod_lt _ hp
  change (L.W.getD (t % L.p) []).length = L.m
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hrows _ (List.getElem_mem hi)

private theorem rec0_row_length (t : Nat) : (lat_rec0.row t).length = lat_rec0.m :=
  row_length_of_shape lat_rec0 (by decide) rec0_shape.2.2.1 rec0_shape.2.2.2.1 t

private theorem rec1_row_length (t : Nat) : (lat_rec1.row t).length = lat_rec1.m :=
  row_length_of_shape lat_rec1 (by decide) rec1_shape.2.2.1 rec1_shape.2.2.2.1 t

private theorem rec2_row_length (t : Nat) : (lat_rec2.row t).length = lat_rec2.m :=
  row_length_of_shape lat_rec2 (by decide) rec2_shape.2.2.1 rec2_shape.2.2.2.1 t

private theorem p12m9_row_length (t : Nat) : (lat_p12m9.row t).length = lat_p12m9.m :=
  row_length_of_shape lat_p12m9 (by decide) p12m9_shape.2.2.1 p12m9_shape.2.2.2.1 t

/-- Exact rec0 pointwise coefficient classification for every positive advance. -/
theorem rec0_pointwise_oddComplement_all_d_iff (t d e : Nat)
    (hd : 1 ≤ d) (he : e ≤ 1) :
    (lat_rec0.G t d % 2 = 1 ∧
      ∀ j, j < lat_rec0.m →
        (lat_rec0.row (t + d)).getD
            ((j + (lat_rec0.G t d + 1 - e) / 2) % lat_rec0.m) 0 +
          (lat_rec0.row t).getD j 0 = 18) ↔
      (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62) := by
  rw [← oddComplement_iff_pointwise lat_rec0 t d e (by decide)
    (rec0_row_length t) (rec0_row_length (t + d))]
  exact rec0_oddComplement_all_d_iff t d e hd he

/-- Exact rec1 pointwise coefficient classification for every positive advance. -/
theorem rec1_pointwise_oddComplement_all_d_iff (t d e : Nat)
    (hd : 1 ≤ d) (he : e ≤ 1) :
    (lat_rec1.G t d % 2 = 1 ∧
      ∀ j, j < lat_rec1.m →
        (lat_rec1.row (t + d)).getD
            ((j + (lat_rec1.G t d + 1 - e) / 2) % lat_rec1.m) 0 +
          (lat_rec1.row t).getD j 0 = 18) ↔
      (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62) := by
  rw [← oddComplement_iff_pointwise lat_rec1 t d e (by decide)
    (rec1_row_length t) (rec1_row_length (t + d))]
  exact rec1_oddComplement_all_d_iff t d e hd he

/-- No rec2 pointwise coefficient complement has odd overflow. -/
theorem rec2_no_pointwise_oddComplement_all_d (t d e : Nat)
    (hd : 1 ≤ d) (he : e ≤ 1) :
    ¬ (lat_rec2.G t d % 2 = 1 ∧
      ∀ j, j < lat_rec2.m →
        (lat_rec2.row (t + d)).getD
            ((j + (lat_rec2.G t d + 1 - e) / 2) % lat_rec2.m) 0 +
          (lat_rec2.row t).getD j 0 = 18) := by
  intro h
  exact rec2_no_oddComplement_all_d t d e hd he
    ((oddComplement_iff_pointwise lat_rec2 t d e (by decide)
      (rec2_row_length t) (rec2_row_length (t + d))).mpr h)

/-- No p12/m9 pointwise coefficient complement has odd overflow. -/
theorem p12m9_no_pointwise_oddComplement_all_d (t d e : Nat)
    (hd : 1 ≤ d) (he : e ≤ 1) :
    ¬ (lat_p12m9.G t d % 2 = 1 ∧
      ∀ j, j < lat_p12m9.m →
        (lat_p12m9.row (t + d)).getD
            ((j + (lat_p12m9.G t d + 1 - e) / 2) % lat_p12m9.m) 0 +
          (lat_p12m9.row t).getD j 0 = 18) := by
  intro h
  exact p12m9_no_oddComplement_all_d t d e hd he
    ((oddComplement_iff_pointwise lat_p12m9 t d e (by decide)
      (p12m9_row_length t) (p12m9_row_length (t + d))).mpr h)

end K1Twist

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
