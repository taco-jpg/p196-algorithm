import P196.K1Finite.CentreDisplacement
import P196.K1Finite.PeriodicComplementCarries

/-!
The original stored coefficient rows, the original two-pass ascending
carries, and the original overflow-preservation condition at every positive
arithmetic-centre advance. Existing coefficient classifications supply the
18/62 residues; no lattice alignment table or carry census is recomputed.
These are periodic-row alignment statements, not physical-centre witnesses.
Source is pending strict compilation, dependency replay, and axiom audit.
-/

namespace K1Twist

/-- The three exact conditions checked by Agent14: coefficient complement,
complement of the original two-pass incoming carries, and overflow-word
preservation. The source phase is t and the target phase is t+d. -/
def SteadyComplement (L : Lat) (t d s : Nat) : Prop :=
  (∀ j, j < L.m →
    (L.row (t + d)).getD ((j + s) % L.m) 0 + (L.row t).getD j 0 = 18) ∧
  (∀ j, j < L.m →
    twoPassCarry (L.row t) j + twoPassCarry (L.row (t + d)) ((j + s) % L.m) = 1) ∧
  (∀ i, i < L.p → L.g.getD i 0 = L.g.getD ((i + d) % L.p) 0)

private theorem row_mem_of_shape (L : Lat) (hp : 0 < L.p)
    (hW : L.W.length = L.p) (t : Nat) : L.row t ∈ L.W := by
  have hi : t % L.p < L.W.length := by
    rw [hW]
    exact Nat.mod_lt _ hp
  change L.W.getD (t % L.p) [] ∈ L.W
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

private theorem row_bound_of_shape (L : Lat) (hp : 0 < L.p)
    (hW : L.W.length = L.p) (hb : ∀ r ∈ L.W, ∀ x ∈ r, x ≤ 18)
    (t : Nat) : ∀ x ∈ L.row t, x ≤ 18 :=
  hb _ (row_mem_of_shape L hp hW t)

/-- A reset exists at every rec0 phase. Other coefficients may equal 9. -/
theorem rec0_row_reset (t : Nat) :
    ∃ j, j < lat_rec0.m ∧ (lat_rec0.row t).getD j 0 ≠ 9 := by
  have hhead : ∀ r ∈ lat_rec0.W, r.getD 0 0 ≠ 9 := by decide +kernel
  exact ⟨0, by decide,
    hhead _ (row_mem_of_shape lat_rec0 (by decide) rec0_shape.2.2.1 t)⟩

/-- A reset exists at every rec1 phase, without excluding neutral cells. -/
theorem rec1_row_reset (t : Nat) :
    ∃ j, j < lat_rec1.m ∧ (lat_rec1.row t).getD j 0 ≠ 9 := by
  have hhead : ∀ r ∈ lat_rec1.W, r.getD 0 0 ≠ 9 := by decide +kernel
  exact ⟨0, by decide,
    hhead _ (row_mem_of_shape lat_rec1 (by decide) rec1_shape.2.2.1 t)⟩

/-- The original rec2 rows also have a reset at every phase. -/
theorem rec2_row_reset (t : Nat) :
    ∃ j, j < lat_rec2.m ∧ (lat_rec2.row t).getD j 0 ≠ 9 := by
  have hhead : ∀ r ∈ lat_rec2.W, r.getD 0 0 ≠ 9 := by decide +kernel
  exact ⟨0, by decide,
    hhead _ (row_mem_of_shape lat_rec2 (by decide) rec2_shape.2.2.1 t)⟩

/-- The original p12/m9 rows have a reset at every phase. -/
theorem p12m9_row_reset (t : Nat) :
    ∃ j, j < lat_p12m9.m ∧ (lat_p12m9.row t).getD j 0 ≠ 9 := by
  have hhead : ∀ r ∈ lat_p12m9.W, r.getD 0 0 ≠ 9 := by decide +kernel
  exact ⟨0, by decide,
    hhead _ (row_mem_of_shape lat_p12m9 (by decide) p12m9_shape.2.2.1 t)⟩

/-- An even advance preserves the original alternating overflow word. -/
theorem rec0_even_advance_preserves_overflow (d : Nat) (hd : d % 2 = 0) :
    ∀ i, i < lat_rec0.p →
      lat_rec0.g.getD i 0 = lat_rec0.g.getD ((i + d) % lat_rec0.p) 0 := by
  intro i hi
  change i < 8 at hi
  have hiCases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
      i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have hdCases : d % 8 = 0 ∨ d % 8 = 2 ∨ d % 8 = 4 ∨ d % 8 = 6 := by omega
  change ([1,0,1,0,1,0,1,0] : List Nat).getD i 0 =
    ([1,0,1,0,1,0,1,0] : List Nat).getD ((i + d) % 8) 0
  rw [Nat.add_mod]
  rcases hiCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hdCases with h | h | h | h <;> simp [h]

/-- rec1 has the same stored alternating overflow word. -/
theorem rec1_even_advance_preserves_overflow (d : Nat) (hd : d % 2 = 0) :
    ∀ i, i < lat_rec1.p →
      lat_rec1.g.getD i 0 = lat_rec1.g.getD ((i + d) % lat_rec1.p) 0 :=
  rec0_even_advance_preserves_overflow d hd

private theorem steadyComplement_of_coefficients
    (L : Lat) (hp : 0 < L.p) (hm : 0 < L.m)
    (hW : L.W.length = L.p) (hrows : ∀ r ∈ L.W, r.length = L.m)
    (hb : ∀ r ∈ L.W, ∀ x ∈ r, x ≤ 18)
    (hr : ∀ t, ∃ j, j < L.m ∧ (L.row t).getD j 0 ≠ 9)
    (t d s : Nat)
    (hcoeff : ∀ j, j < L.m →
      (L.row (t + d)).getD ((j + s) % L.m) 0 + (L.row t).getD j 0 = 18)
    (hclock : ∀ i, i < L.p → L.g.getD i 0 = L.g.getD ((i + d) % L.p) 0) :
    SteadyComplement L t d s := by
  refine ⟨hcoeff, ?_, hclock⟩
  exact twoPassCarry_complement_of_pointwise (L.row t) (L.row (t + d)) L.m s
    (row_length_of_shape L hp hW hrows t)
    (row_length_of_shape L hp hW hrows (t + d)) hm
    (row_bound_of_shape L hp hW hb t) (row_bound_of_shape L hp hW hb (t + d))
    (hr t) hcoeff

/-- Exact rec0 classification with the original steady incoming carries and
overflow preservation, for every starting length, phase, and positive advance. -/
theorem rec0_centre_steadyComplement_all_d_iff (n t d : Nat) (hd : 1 ≤ d) :
    SteadyComplement lat_rec0 t d
        ((n + lat_rec0.G t d + 1) / 2 - (n + 1) / 2) ↔
      (n % 2 = 0 ∧ d % 80 = 18) ∨ (n % 2 = 1 ∧ d % 80 = 62) := by
  constructor
  · intro h
    exact (rec0_centre_complement_all_d_iff n t d hd).mp h.1
  · intro h
    have heven : d % 2 = 0 := by rcases h with h | h <;> omega
    exact steadyComplement_of_coefficients lat_rec0 (by decide) (by decide)
      rec0_shape.2.2.1 rec0_shape.2.2.2.1 rec0_shape.2.2.2.2.1 rec0_row_reset
      t d ((n + lat_rec0.G t d + 1) / 2 - (n + 1) / 2)
      ((rec0_centre_complement_all_d_iff n t d hd).mpr h)
      (rec0_even_advance_preserves_overflow d heven)

/-- The same exact full alignment classification for the original rec1 rows. -/
theorem rec1_centre_steadyComplement_all_d_iff (n t d : Nat) (hd : 1 ≤ d) :
    SteadyComplement lat_rec1 t d
        ((n + lat_rec1.G t d + 1) / 2 - (n + 1) / 2) ↔
      (n % 2 = 0 ∧ d % 80 = 18) ∨ (n % 2 = 1 ∧ d % 80 = 62) := by
  constructor
  · intro h
    exact (rec1_centre_complement_all_d_iff n t d hd).mp h.1
  · intro h
    have heven : d % 2 = 0 := by rcases h with h | h <;> omega
    exact steadyComplement_of_coefficients lat_rec1 (by decide) (by decide)
      rec1_shape.2.2.1 rec1_shape.2.2.2.1 rec1_shape.2.2.2.2.1 rec1_row_reset
      t d ((n + lat_rec1.G t d + 1) / 2 - (n + 1) / 2)
      ((rec1_centre_complement_all_d_iff n t d hd).mpr h)
      (rec1_even_advance_preserves_overflow d heven)

/-- rec2 has no coefficient-and-steady-carry complement at the arithmetic
centre displacement, for either parity and every positive advance. -/
theorem rec2_no_centre_steadyComplement_all_d (n t d : Nat) (hd : 1 ≤ d) :
    ¬ SteadyComplement lat_rec2 t d
      ((n + lat_rec2.G t d + 1) / 2 - (n + 1) / 2) := by
  intro h
  exact rec2_no_centre_complement_all_d n t d hd h.1

/-- The corresponding complete exclusion for the original p12/m9 rows. -/
theorem p12m9_no_centre_steadyComplement_all_d (n t d : Nat) (hd : 1 ≤ d) :
    ¬ SteadyComplement lat_p12m9 t d
      ((n + lat_p12m9.G t d + 1) / 2 - (n + 1) / 2) := by
  intro h
  exact p12m9_no_centre_complement_all_d n t d hd h.1

end K1Twist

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
