import P196.K1Finite.CentreDisplacement

/-!
All-positive ordinary centre-return classification from the original Agent14
phase tables. No finite table, lattice, carry field, or census is recomputed.
The even-overflow premise is retained in both counter and full-row statements.
These are exact periodic-row alignment results, not physical-centre witnesses.
Source is pending strict compilation, canonical replay, and exact-type audit.
-/

namespace K1Twist

private theorem ordRet_append
    (A B : List (Nat × Nat × Nat × Nat × Nat)) :
    ordRet (A ++ B) = ordRet A ++ ordRet B := by
  simp only [ordRet, List.filter_append, List.map_append]

private theorem ordRet_cons (r : Nat × Nat × Nat × Nat × Nat)
    (A : List (Nat × Nat × Nat × Nat × Nat)) :
    ordRet (r :: A) = ordRet [r] ++ ordRet A :=
  ordRet_append [r] A

private theorem ordRet_singleton_hit (t d k g a b : Nat) :
    (t, k) ∈ ordRet [(t, d, g, a, b)] ↔
      k = d ∧ g % 2 = 0 ∧ b = 0 := by
  by_cases hg : g % 2 = 0 <;>
    by_cases hb : b = 0 <;>
    simp [ordRet, hg, hb]

/-- Exact meaning of membership in the original ordinary-return scan. The
interval includes its lower endpoint and excludes its upper endpoint. -/
theorem ordRet_scan_iff (L : Lat) (t f d k : Nat) :
    (t, k) ∈ ordRet (L.scan t f d (L.G t d)) ↔
      d ≤ k ∧ k < d + f ∧ L.G t k % 2 = 0 ∧
        L.ordMis t k (L.G t k / 2) = 0 := by
  induction f generalizing d with
  | zero =>
      simp [Lat.scan, ordRet] <;> omega
  | succ f ih =>
      let r : Nat × Nat × Nat × Nat × Nat :=
        if L.G t d % 2 = 0 then
          (t, d, L.G t d, L.mis t d (L.G t d / 2),
            L.ordMis t d (L.G t d / 2))
        else
          (t, d, L.G t d, L.mis t d ((L.G t d + 1) / 2),
            L.mis t d (L.G t d / 2))
      have hs : L.scan t (f + 1) d (L.G t d) =
          r :: L.scan t f (d + 1) (L.G t (d + 1)) := by
        rfl
      have hh : (t, k) ∈ ordRet [r] ↔
          k = d ∧ L.G t d % 2 = 0 ∧ L.ordMis t d (L.G t d / 2) = 0 := by
        dsimp [r]
        by_cases hg : L.G t d % 2 = 0 <;>
          simp [hg, ordRet_singleton_hit]
      rw [hs, ordRet_cons, List.mem_append, hh, ih (d + 1)]
      constructor
      · intro h
        rcases h with h | h
        · rcases h with ⟨hk, he, hm⟩
          subst k
          exact ⟨Nat.le_refl _, by omega, he, hm⟩
        · rcases h with ⟨hlo, hhi, he, hm⟩
          exact ⟨by omega, by omega, he, hm⟩
      · rintro ⟨hlo, hhi, he, hm⟩
        by_cases hk : k = d
        · left
          subst k
          exact ⟨rfl, he, hm⟩
        · right
          exact ⟨by omega, by omega, he, hm⟩

private theorem cntO_zero_iff_common_prefix (A B : List Nat) :
    cntO A B = 0 ↔
      ∀ i, i < A.length → i < B.length → A.getD i 0 = B.getD i 0 := by
  induction A generalizing B with
  | nil => simp [cntO]
  | cons a A ih =>
      cases B with
      | nil => simp [cntO]
      | cons b B =>
          have hh : cntO (a :: A) (b :: B) = 0 ↔
              a = b ∧ cntO A B = 0 := by
            by_cases hab : a = b <;> simp [cntO, hab]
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

/-- Zero original ordinary mismatches means equality at every original row
coordinate. Both row lengths and positive spatial width remain explicit. -/
theorem ordMis_zero_iff_pointwise (L : Lat) (t d s : Nat) (hm : 0 < L.m)
    (hsource : (L.row t).length = L.m)
    (htarget : (L.row (t + d)).length = L.m) :
    L.ordMis t d s = 0 ↔
      ∀ j, j < L.m →
        (L.row (t + d)).getD ((j + s) % L.m) 0 = (L.row t).getD j 0 := by
  have hcover : (L.row t).length ≤
      (((L.row (t + d)) ++ (L.row (t + d))).drop (s % L.m)).length := by
    have hs := Nat.mod_lt s hm
    simp only [List.length_drop, List.length_append, hsource, htarget]
    omega
  unfold Lat.ordMis
  rw [cntO_zero_iff_common_prefix]
  constructor
  · intro h j hj
    have he := h j (by omega) (by omega)
    rw [double_drop_getD_eq_mod (L.row (t + d)) L.m s j htarget hm hj] at he
    exact he.symm
  · intro h j hj _
    have hj' : j < L.m := by omega
    rw [double_drop_getD_eq_mod (L.row (t + d)) L.m s j htarget hm hj']
    exact (h j hj').symm

private theorem ordMis_start_mod (L : Lat) (t d s : Nat) :
    L.ordMis (t % L.p) d s = L.ordMis t d s := by
  unfold Lat.ordMis Lat.row
  rw [Nat.mod_mod, Nat.mod_add_mod]

private theorem ordinary_start_mod (L : Lat) (t d : Nat) :
    (L.G (t % L.p) d % 2 = 0 ∧
      L.ordMis (t % L.p) d (L.G (t % L.p) d / 2) = 0) ↔
      (L.G t d % 2 = 0 ∧ L.ordMis t d (L.G t d / 2) = 0) := by
  simp only [G_mod, ordMis_start_mod]

private theorem ordinary_return_congr (L : Lat) (t d d0 X : Nat)
    (hrow : (t + d) % L.p = (t + d0) % L.p)
    (hperiod : L.G t d = L.G t d0 + 2 * (L.m * X)) :
    (L.G t d % 2 = 0 ∧ L.ordMis t d (L.G t d / 2) = 0) ↔
      (L.G t d0 % 2 = 0 ∧ L.ordMis t d0 (L.G t d0 / 2) = 0) := by
  have hshift : (L.G t d / 2) % L.m = (L.G t d0 / 2) % L.m := by
    rw [hperiod]
    exact half_shift_mod (L.G t d0) L.m X 1 (by decide)
  have hm := ordMis_congr L t d d0 (L.G t d / 2) (L.G t d0 / 2) hrow hshift
  rw [hm]
  constructor <;> rintro ⟨he, hz⟩ <;> exact ⟨by omega, hz⟩

private theorem ordinary_finite_iff (L : Lat)
    (hT : ∀ t, t < L.p →
      ordRet (L.scan t L.L 1 (L.G t 1)) = [(t, L.L)])
    (t d : Nat) (ht : t < L.p) (hlo : 1 ≤ d) (hhi : d ≤ L.L) :
    (L.G t d % 2 = 0 ∧ L.ordMis t d (L.G t d / 2) = 0) ↔ d = L.L := by
  have hm : (L.G t d % 2 = 0 ∧ L.ordMis t d (L.G t d / 2) = 0) ↔
      (t, d) ∈ ordRet (L.scan t L.L 1 (L.G t 1)) := by
    rw [ordRet_scan_iff]
    exact ⟨fun h => ⟨hlo, by omega, h⟩, fun h => h.2.2⟩
  rw [hT t ht] at hm
  simpa using hm

private theorem ordinary_all_positive_iff (L : Lat) (hp : 0 < L.p) (c : Nat)
    (hLc : L.L = L.p * c) (hLpos : 0 < L.L)
    (hG : ∀ t, t < L.p → L.G t L.p = L.S)
    (hc : (c * L.S) % (2 * L.m) = 0)
    (hT : ∀ t, t < L.p →
      ordRet (L.scan t L.L 1 (L.G t 1)) = [(t, L.L)])
    (t d : Nat) (hd : 1 ≤ d) :
    (L.G t d % 2 = 0 ∧ L.ordMis t d (L.G t d / 2) = 0) ↔ d % L.L = 0 := by
  let t0 := t % L.p
  have ht0 : t0 < L.p := Nat.mod_lt t hp
  obtain ⟨d0, X, hlo, hhi, _, hres, hrow, hperiod⟩ :=
    reduce_positive_remainder L hp c hLc hLpos hG hc t0 d hd
  calc
    (L.G t d % 2 = 0 ∧ L.ordMis t d (L.G t d / 2) = 0) ↔
        (L.G t0 d % 2 = 0 ∧ L.ordMis t0 d (L.G t0 d / 2) = 0) :=
      (ordinary_start_mod L t d).symm
    _ ↔ (L.G t0 d0 % 2 = 0 ∧ L.ordMis t0 d0 (L.G t0 d0 / 2) = 0) :=
      ordinary_return_congr L t0 d d0 X hrow hperiod
    _ ↔ d0 = L.L := ordinary_finite_iff L hT t0 d0 ht0 hlo hhi
    _ ↔ d % L.L = 0 := by
      constructor
      · intro h
        rw [h, Nat.mod_self] at hres
        exact hres
      · intro h
        by_contra hne
        have hlt : d0 < L.L := by omega
        have hsmall := Nat.mod_eq_of_lt hlt
        omega

private theorem rec0_ordRet (t : Nat) (ht : t < lat_rec0.p) :
    ordRet (lat_rec0.scan t lat_rec0.L 1 (lat_rec0.G t 1)) = [(t, lat_rec0.L)] := by
  change t < 8 at ht
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rec0_t0_table.2.2.2.1
  · exact rec0_t1_table.2.2.2.1
  · exact rec0_t2_table.2.2.2.1
  · exact rec0_t3_table.2.2.2.1
  · exact rec0_t4_table.2.2.2.1
  · exact rec0_t5_table.2.2.2.1
  · exact rec0_t6_table.2.2.2.1
  · exact rec0_t7_table.2.2.2.1

private theorem rec1_ordRet (t : Nat) (ht : t < lat_rec1.p) :
    ordRet (lat_rec1.scan t lat_rec1.L 1 (lat_rec1.G t 1)) = [(t, lat_rec1.L)] := by
  change t < 8 at ht
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rec1_t0_table.2.2.2.1
  · exact rec1_t1_table.2.2.2.1
  · exact rec1_t2_table.2.2.2.1
  · exact rec1_t3_table.2.2.2.1
  · exact rec1_t4_table.2.2.2.1
  · exact rec1_t5_table.2.2.2.1
  · exact rec1_t6_table.2.2.2.1
  · exact rec1_t7_table.2.2.2.1

private theorem rec2_ordRet (t : Nat) (ht : t < lat_rec2.p) :
    ordRet (lat_rec2.scan t lat_rec2.L 1 (lat_rec2.G t 1)) = [(t, lat_rec2.L)] := by
  change t < 8 at ht
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rec2_t0_table.2.2.2.1
  · exact rec2_t1_table.2.2.2.1
  · exact rec2_t2_table.2.2.2.1
  · exact rec2_t3_table.2.2.2.1
  · exact rec2_t4_table.2.2.2.1
  · exact rec2_t5_table.2.2.2.1
  · exact rec2_t6_table.2.2.2.1
  · exact rec2_t7_table.2.2.2.1

private theorem p12m9_ordRet (t : Nat) (ht : t < lat_p12m9.p) :
    ordRet (lat_p12m9.scan t lat_p12m9.L 1 (lat_p12m9.G t 1)) = [(t, lat_p12m9.L)] := by
  change t < 12 at ht
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
      t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p12m9_t0_table.2.2.2.1
  · exact p12m9_t1_table.2.2.2.1
  · exact p12m9_t2_table.2.2.2.1
  · exact p12m9_t3_table.2.2.2.1
  · exact p12m9_t4_table.2.2.2.1
  · exact p12m9_t5_table.2.2.2.1
  · exact p12m9_t6_table.2.2.2.1
  · exact p12m9_t7_table.2.2.2.1
  · exact p12m9_t8_table.2.2.2.1
  · exact p12m9_t9_table.2.2.2.1
  · exact p12m9_t10_table.2.2.2.1
  · exact p12m9_t11_table.2.2.2.1

/-- All-positive ordinary counter returns for the original rec0 lattice. -/
theorem rec0_ordinary_centre_return_iff (t d : Nat) (hd : 1 ≤ d) :
    (lat_rec0.G t d % 2 = 0 ∧ lat_rec0.ordMis t d (lat_rec0.G t d / 2) = 0) ↔
      d % 80 = 0 := by
  exact ordinary_all_positive_iff lat_rec0 (by decide) 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rec0_ordRet t d hd

/-- All-positive ordinary counter returns for the original rec1 lattice. -/
theorem rec1_ordinary_centre_return_iff (t d : Nat) (hd : 1 ≤ d) :
    (lat_rec1.G t d % 2 = 0 ∧ lat_rec1.ordMis t d (lat_rec1.G t d / 2) = 0) ↔
      d % 80 = 0 := by
  exact ordinary_all_positive_iff lat_rec1 (by decide) 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rec1_ordRet t d hd

/-- All-positive ordinary counter returns for the original rec2 lattice. -/
theorem rec2_ordinary_centre_return_iff (t d : Nat) (hd : 1 ≤ d) :
    (lat_rec2.G t d % 2 = 0 ∧ lat_rec2.ordMis t d (lat_rec2.G t d / 2) = 0) ↔
      d % 192 = 0 := by
  exact ordinary_all_positive_iff lat_rec2 (by decide) 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rec2_ordRet t d hd

/-- All-positive ordinary counter returns for the original p12/m9 lattice. -/
theorem p12m9_ordinary_centre_return_iff (t d : Nat) (hd : 1 ≤ d) :
    (lat_p12m9.G t d % 2 = 0 ∧ lat_p12m9.ordMis t d (lat_p12m9.G t d / 2) = 0) ↔
      d % 72 = 0 := by
  exact ordinary_all_positive_iff lat_p12m9 (by decide) 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) p12m9_ordRet t d hd

private theorem ordinary_pointwise_centre_iff (L : Lat) (n t d : Nat)
    (hm : 0 < L.m) (hsource : (L.row t).length = L.m)
    (htarget : (L.row (t + d)).length = L.m) :
    (L.G t d % 2 = 0 ∧ ∀ j, j < L.m →
      (L.row (t + d)).getD
          ((j + ((n + L.G t d + 1) / 2 - (n + 1) / 2)) % L.m) 0 =
        (L.row t).getD j 0) ↔
      (L.G t d % 2 = 0 ∧ L.ordMis t d (L.G t d / 2) = 0) := by
  have hshift (he : L.G t d % 2 = 0) :
      (n + L.G t d + 1) / 2 - (n + 1) / 2 = L.G t d / 2 := by
    rw [centre_displacement_eq]
    exact even_centre_shift (L.G t d) (n % 2) he (by omega)
  constructor
  · rintro ⟨he, hrows⟩
    refine ⟨he, ?_⟩
    apply (ordMis_zero_iff_pointwise L t d (L.G t d / 2) hm hsource htarget).mpr
    rw [hshift he] at hrows
    exact hrows
  · rintro ⟨he, hmis⟩
    refine ⟨he, ?_⟩
    rw [hshift he]
    exact (ordMis_zero_iff_pointwise L t d (L.G t d / 2) hm hsource htarget).mp hmis

/-- Exact rec0 full-row equality at the actual arithmetic centre. The
even-overflow condition is part of the statement, for every starting length. -/
theorem rec0_pointwise_ordinary_centre_return_iff (n t d : Nat) (hd : 1 ≤ d) :
    (lat_rec0.G t d % 2 = 0 ∧ ∀ j, j < lat_rec0.m →
      (lat_rec0.row (t + d)).getD
          ((j + ((n + lat_rec0.G t d + 1) / 2 - (n + 1) / 2)) % lat_rec0.m) 0 =
        (lat_rec0.row t).getD j 0) ↔ d % 80 = 0 := by
  rw [ordinary_pointwise_centre_iff lat_rec0 n t d (by decide)
    (row_length_of_shape lat_rec0 (by decide) rec0_shape.2.2.1 rec0_shape.2.2.2.1 t)
    (row_length_of_shape lat_rec0 (by decide) rec0_shape.2.2.1 rec0_shape.2.2.2.1 (t + d))]
  exact rec0_ordinary_centre_return_iff t d hd

theorem rec1_pointwise_ordinary_centre_return_iff (n t d : Nat) (hd : 1 ≤ d) :
    (lat_rec1.G t d % 2 = 0 ∧ ∀ j, j < lat_rec1.m →
      (lat_rec1.row (t + d)).getD
          ((j + ((n + lat_rec1.G t d + 1) / 2 - (n + 1) / 2)) % lat_rec1.m) 0 =
        (lat_rec1.row t).getD j 0) ↔ d % 80 = 0 := by
  rw [ordinary_pointwise_centre_iff lat_rec1 n t d (by decide)
    (row_length_of_shape lat_rec1 (by decide) rec1_shape.2.2.1 rec1_shape.2.2.2.1 t)
    (row_length_of_shape lat_rec1 (by decide) rec1_shape.2.2.1 rec1_shape.2.2.2.1 (t + d))]
  exact rec1_ordinary_centre_return_iff t d hd

theorem rec2_pointwise_ordinary_centre_return_iff (n t d : Nat) (hd : 1 ≤ d) :
    (lat_rec2.G t d % 2 = 0 ∧ ∀ j, j < lat_rec2.m →
      (lat_rec2.row (t + d)).getD
          ((j + ((n + lat_rec2.G t d + 1) / 2 - (n + 1) / 2)) % lat_rec2.m) 0 =
        (lat_rec2.row t).getD j 0) ↔ d % 192 = 0 := by
  rw [ordinary_pointwise_centre_iff lat_rec2 n t d (by decide)
    (row_length_of_shape lat_rec2 (by decide) rec2_shape.2.2.1 rec2_shape.2.2.2.1 t)
    (row_length_of_shape lat_rec2 (by decide) rec2_shape.2.2.1 rec2_shape.2.2.2.1 (t + d))]
  exact rec2_ordinary_centre_return_iff t d hd

theorem p12m9_pointwise_ordinary_centre_return_iff (n t d : Nat) (hd : 1 ≤ d) :
    (lat_p12m9.G t d % 2 = 0 ∧ ∀ j, j < lat_p12m9.m →
      (lat_p12m9.row (t + d)).getD
          ((j + ((n + lat_p12m9.G t d + 1) / 2 - (n + 1) / 2)) % lat_p12m9.m) 0 =
        (lat_p12m9.row t).getD j 0) ↔ d % 72 = 0 := by
  rw [ordinary_pointwise_centre_iff lat_p12m9 n t d (by decide)
    (row_length_of_shape lat_p12m9 (by decide) p12m9_shape.2.2.1 p12m9_shape.2.2.2.1 t)
    (row_length_of_shape lat_p12m9 (by decide) p12m9_shape.2.2.1 p12m9_shape.2.2.2.1 (t + d))]
  exact p12m9_ordinary_centre_return_iff t d hd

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

end K1Twist
