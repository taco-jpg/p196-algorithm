import P196.K1Finite.ParityFlipReduction
import P196.K1Finite.ParityFlipScan

/-!
All-positive-advance coefficient-complement classification for the four
original stored lattices. The finite scan equalities are reused directly.
No physical-centre realization, steady-carry alignment, or actual-196 theorem
is asserted. Pending strict compilation, replay, and endpoint axiom audit.
-/

namespace K1Twist

private theorem rec0_flipList (t : Nat) (ht : t < lat_rec0.p) :
    flipList (lat_rec0.scan t lat_rec0.L 1 (lat_rec0.G t 1)) =
      [(t, 0, 18, 9, 5), (t, 1, 62, 31, 15)] := by
  have hb : t < 8 := ht
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨
      t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rec0_t0_table.2.2.2.2
  · exact rec0_t1_table.2.2.2.2
  · exact rec0_t2_table.2.2.2.2
  · exact rec0_t3_table.2.2.2.2
  · exact rec0_t4_table.2.2.2.2
  · exact rec0_t5_table.2.2.2.2
  · exact rec0_t6_table.2.2.2.2
  · exact rec0_t7_table.2.2.2.2

private theorem rec1_flipList (t : Nat) (ht : t < lat_rec1.p) :
    flipList (lat_rec1.scan t lat_rec1.L 1 (lat_rec1.G t 1)) =
      [(t, 0, 18, 9, 5), (t, 1, 62, 31, 15)] := by
  have hb : t < 8 := ht
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨
      t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rec1_t0_table.2.2.2.2
  · exact rec1_t1_table.2.2.2.2
  · exact rec1_t2_table.2.2.2.2
  · exact rec1_t3_table.2.2.2.2
  · exact rec1_t4_table.2.2.2.2
  · exact rec1_t5_table.2.2.2.2
  · exact rec1_t6_table.2.2.2.2
  · exact rec1_t7_table.2.2.2.2

private theorem rec2_flipList (t : Nat) (ht : t < lat_rec2.p) :
    flipList (lat_rec2.scan t lat_rec2.L 1 (lat_rec2.G t 1)) = [] := by
  have hb : t < 8 := ht
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨
      t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rec2_t0_table.2.2.2.2
  · exact rec2_t1_table.2.2.2.2
  · exact rec2_t2_table.2.2.2.2
  · exact rec2_t3_table.2.2.2.2
  · exact rec2_t4_table.2.2.2.2
  · exact rec2_t5_table.2.2.2.2
  · exact rec2_t6_table.2.2.2.2
  · exact rec2_t7_table.2.2.2.2

private theorem p12m9_flipList (t : Nat) (ht : t < lat_p12m9.p) :
    flipList (lat_p12m9.scan t lat_p12m9.L 1 (lat_p12m9.G t 1)) = [] := by
  have hb : t < 12 := ht
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨
      t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
      t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact p12m9_t0_table.2.2.2.2
  · exact p12m9_t1_table.2.2.2.2
  · exact p12m9_t2_table.2.2.2.2
  · exact p12m9_t3_table.2.2.2.2
  · exact p12m9_t4_table.2.2.2.2
  · exact p12m9_t5_table.2.2.2.2
  · exact p12m9_t6_table.2.2.2.2
  · exact p12m9_t7_table.2.2.2.2
  · exact p12m9_t8_table.2.2.2.2
  · exact p12m9_t9_table.2.2.2.2
  · exact p12m9_t10_table.2.2.2.2
  · exact p12m9_t11_table.2.2.2.2

private theorem finite_two_entries_iff (L : Lat) (hL : L.L = 80)
    (hflip : ∀ t, t < L.p →
      flipList (L.scan t L.L 1 (L.G t 1)) =
        [(t, 0, 18, 9, 5), (t, 1, 62, 31, 15)])
    (t d e : Nat) (ht : t < L.p) (hd : 1 ≤ d) (hu : d ≤ 80)
    (he : e ≤ 1) :
    OddComplement L t d e ↔ (e = 0 ∧ d = 18) ∨ (e = 1 ∧ d = 62) := by
  unfold OddComplement
  rw [odd_complement_iff_mem_flipList_scan L t e L.L 1 d he hd (by omega),
    hflip t ht]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨g, s, h⟩
    rcases h with ⟨heq, hdq, _, _⟩ | ⟨heq, hdq, _, _⟩
    · exact Or.inl ⟨heq, hdq⟩
    · exact Or.inr ⟨heq, hdq⟩
  · rintro (⟨heq, hdq⟩ | ⟨heq, hdq⟩)
    · exact ⟨9, 5, Or.inl ⟨heq, hdq, rfl, rfl⟩⟩
    · exact ⟨31, 15, Or.inr ⟨heq, hdq, rfl, rfl⟩⟩

private theorem finite_empty_excludes (L : Lat)
    (hflip : ∀ t, t < L.p →
      flipList (L.scan t L.L 1 (L.G t 1)) = [])
    (t d e : Nat) (ht : t < L.p) (hd : 1 ≤ d) (hu : d ≤ L.L)
    (he : e ≤ 1) : ¬ OddComplement L t d e := by
  intro h
  have hm := (odd_complement_iff_mem_flipList_scan L t e L.L 1 d
    he hd (by omega)).mp h
  rw [hflip t ht] at hm
  rcases hm with ⟨g, s, hmem⟩
  exact List.not_mem_nil hmem

private theorem all_d_from_two_entries (L : Lat) (hp : 0 < L.p) (c : Nat)
    (hLc : L.L = L.p * c)
    (hG : ∀ t, t < L.p → L.G t L.p = L.S)
    (hc : (c * L.S) % (2 * L.m) = 0) (hL : L.L = 80)
    (hflip : ∀ t, t < L.p →
      flipList (L.scan t L.L 1 (L.G t 1)) =
        [(t, 0, 18, 9, 5), (t, 1, 62, 31, 15)])
    (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    OddComplement L t d e ↔
      (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62) := by
  let t0 := t % L.p
  have ht0 : t0 < L.p := Nat.mod_lt _ hp
  obtain ⟨d0, X, hlo, hhi, _, hmod, hrow, hperiod⟩ :=
    reduce_positive_remainder L hp c hLc (by omega) hG hc t0 d hd
  have hu : d0 ≤ 80 := by omega
  have hmod80 : d % 80 = d0 % 80 := by simpa only [hL] using hmod
  calc
    OddComplement L t d e ↔ OddComplement L t0 d0 e :=
      (oddComplement_start_mod L t d e).symm.trans
        (oddComplement_congr L t0 d d0 X e he hrow hperiod)
    _ ↔ (e = 0 ∧ d0 = 18) ∨ (e = 1 ∧ d0 = 62) :=
      finite_two_entries_iff L hL hflip t0 d0 e ht0 hlo hu he
    _ ↔ (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62) := by omega

private theorem no_all_d_from_empty (L : Lat) (hp : 0 < L.p) (c : Nat)
    (hLc : L.L = L.p * c) (hLpos : 0 < L.L)
    (hG : ∀ t, t < L.p → L.G t L.p = L.S)
    (hc : (c * L.S) % (2 * L.m) = 0)
    (hflip : ∀ t, t < L.p →
      flipList (L.scan t L.L 1 (L.G t 1)) = [])
    (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    ¬ OddComplement L t d e := by
  intro h
  let t0 := t % L.p
  have ht0 : t0 < L.p := Nat.mod_lt _ hp
  obtain ⟨d0, X, hlo, hhi, _, _, hrow, hperiod⟩ :=
    reduce_positive_remainder L hp c hLc hLpos hG hc t0 d hd
  have h0 : OddComplement L t0 d0 e :=
    (oddComplement_congr L t0 d d0 X e he hrow hperiod).mp
      ((oddComplement_start_mod L t d e).mpr h)
  exact finite_empty_excludes L hflip t0 d0 e ht0 hlo hhi he h0

/-- All starting phases and all positive advances for the original rec0 rows. -/
theorem rec0_oddComplement_all_d_iff (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    OddComplement lat_rec0 t d e ↔
      (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62) := by
  exact all_d_from_two_entries lat_rec0 (by decide) 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rec0_shape.2.2.2.2.2 rec0_flipList t d e hd he

/-- All starting phases and all positive advances for the original rec1 rows. -/
theorem rec1_oddComplement_all_d_iff (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    OddComplement lat_rec1 t d e ↔
      (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62) := by
  exact all_d_from_two_entries lat_rec1 (by decide) 10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rec1_shape.2.2.2.2.2 rec1_flipList t d e hd he

/-- The original rec2 rows have no parity-changing coefficient complement. -/
theorem rec2_no_oddComplement_all_d (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    ¬ OddComplement lat_rec2 t d e := by
  exact no_all_d_from_empty lat_rec2 (by decide) 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rec2_flipList t d e hd he

/-- The original p12/m9 rows have no parity-changing coefficient complement. -/
theorem p12m9_no_oddComplement_all_d (t d e : Nat) (hd : 1 ≤ d) (he : e ≤ 1) :
    ¬ OddComplement lat_p12m9 t d e := by
  exact no_all_d_from_empty lat_p12m9 (by decide) 6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) p12m9_flipList t d e hd he

/-- Two alternating coefficient complements require a whole 80-step clock. -/
theorem rec0_two_stage_lower_bound (t a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hfirst : OddComplement lat_rec0 t a 0)
    (hsecond : OddComplement lat_rec0 (t + a) b 1) :
    (a + b) % 80 = 0 ∧ 80 ≤ a + b := by
  have hf := (rec0_oddComplement_all_d_iff t a 0 ha (by decide)).mp hfirst
  have hs := (rec0_oddComplement_all_d_iff (t + a) b 1 hb (by decide)).mp hsecond
  have hfa : a % 80 = 18 := by omega
  have hsb : b % 80 = 62 := by omega
  constructor
  · omega
  · omega

/-- The same sharp clock restriction for the original rec1 rows. -/
theorem rec1_two_stage_lower_bound (t a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hfirst : OddComplement lat_rec1 t a 0)
    (hsecond : OddComplement lat_rec1 (t + a) b 1) :
    (a + b) % 80 = 0 ∧ 80 ≤ a + b := by
  have hf := (rec1_oddComplement_all_d_iff t a 0 ha (by decide)).mp hfirst
  have hs := (rec1_oddComplement_all_d_iff (t + a) b 1 hb (by decide)).mp hsecond
  have hfa : a % 80 = 18 := by omega
  have hsb : b % 80 = 62 := by omega
  constructor
  · omega
  · omega

/-- Sharpness only for coefficient-table alignment, with no centre supplied. -/
theorem rec0_two_stage_sharp (t : Nat) :
    OddComplement lat_rec0 t 18 0 ∧
      OddComplement lat_rec0 (t + 18) 62 1 ∧ 18 + 62 = (80 : Nat) := by
  refine ⟨?_, ?_, rfl⟩
  · exact (rec0_oddComplement_all_d_iff t 18 0 (by decide) (by decide)).mpr
      (Or.inl ⟨rfl, by decide⟩)
  · exact (rec0_oddComplement_all_d_iff (t + 18) 62 1 (by decide) (by decide)).mpr
      (Or.inr ⟨rfl, by decide⟩)

/-- Sharpness only for coefficient-table alignment, with no centre supplied. -/
theorem rec1_two_stage_sharp (t : Nat) :
    OddComplement lat_rec1 t 18 0 ∧
      OddComplement lat_rec1 (t + 18) 62 1 ∧ 18 + 62 = (80 : Nat) := by
  refine ⟨?_, ?_, rfl⟩
  · exact (rec1_oddComplement_all_d_iff t 18 0 (by decide) (by decide)).mpr
      (Or.inl ⟨rfl, by decide⟩)
  · exact (rec1_oddComplement_all_d_iff (t + 18) 62 1 (by decide) (by decide)).mpr
      (Or.inr ⟨rfl, by decide⟩)

end K1Twist

#print axioms K1Twist.rec0_oddComplement_all_d_iff
#print axioms K1Twist.rec1_oddComplement_all_d_iff
#print axioms K1Twist.rec2_no_oddComplement_all_d
#print axioms K1Twist.p12m9_no_oddComplement_all_d
#print axioms K1Twist.rec0_two_stage_lower_bound
#print axioms K1Twist.rec1_two_stage_lower_bound
#print axioms K1Twist.rec0_two_stage_sharp
#print axioms K1Twist.rec1_two_stage_sharp
