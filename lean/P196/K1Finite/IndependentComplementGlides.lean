import P196.K1Finite.StoredComplementCarries

/-!
The exact independent time/spatial complement glides of the four original
stored lattices. The source predicates quantify every phase and every column,
as in `agent14_complement_twist.py`; time and space shifts are independent.
The closed finite facts check only the published reduced glide lists using
the original mismatch counter. No lattice data or carry table is copied.

Carry compatibility reuses the existing steady-complement construction.
This draft requires the already existing `steadyComplement_of_coefficients`
theorem to be made public in a later gate; the frozen carry source is unchanged.
No physical-centre realization, finite-centre witness, or196 conclusion follows.
Pending strict compilation, canonical replay, and explicit-type axiom audit.
-/

namespace K1Twist

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- The original `glides(..., complemented=True)` predicate, with unrestricted
natural shifts and the original complete period of source phases. -/
def CoefficientGlide (L : Lat) (d s : Nat) : Prop :=
  ∀ t, t < L.p → ∀ j, j < L.m →
    (L.row (t + d)).getD ((j + s) % L.m) 0 +
      (L.row t).getD j 0 = 18

/-- The exact original `complement_carry_glides` predicate. The carry at a
column is the original two-pass incoming carry. Overflow preservation is
not inserted into this predicate; it is discharged when reusing the existing
steady-complement theorem. -/
def CoefficientCarryGlide (L : Lat) (d s : Nat) : Prop :=
  ∀ t, t < L.p → ∀ j, j < L.m →
    ((L.row (t + d)).getD ((j + s) % L.m) 0 +
      (L.row t).getD j 0 = 18) ∧
    (twoPassCarry (L.row t) j +
      twoPassCarry (L.row (t + d)) ((j + s) % L.m) = 1)

private theorem coefficientGlide_iff_all_mis (L : Lat) (hp : 0 < L.p)
    (hm : 0 < L.m) (hW : L.W.length = L.p)
    (hrows : ∀ r ∈ L.W, r.length = L.m) (d s : Nat) :
    CoefficientGlide L d s ↔ ∀ t, t < L.p → L.mis t d s = 0 := by
  constructor
  · intro h t ht
    exact (mis_zero_iff_pointwise L t d s hm
      (row_length_of_shape L hp hW hrows t)
      (row_length_of_shape L hp hW hrows (t + d))).mpr (h t ht)
  · intro h t ht
    exact (mis_zero_iff_pointwise L t d s hm
      (row_length_of_shape L hp hW hrows t)
      (row_length_of_shape L hp hW hrows (t + d))).mp (h t ht)

private theorem all_mis_mod_iff (L : Lat) (d s : Nat) :
    (∀ t, t < L.p → L.mis t d s = 0) ↔
      ∀ t : Fin L.p, L.mis t.val (d % L.p) (s % L.m) = 0 := by
  have he (t : Nat) : L.mis t d s = L.mis t (d % L.p) (s % L.m) :=
    mis_congr L t d (d % L.p) s (s % L.m)
      (by simp [Nat.add_mod]) (by simp)
  constructor
  · intro h t
    rw [← he t.val]
    exact h t.val t.isLt
  · intro h t ht
    rw [he t]
    exact h ⟨t, ht⟩

/-- Closed verification of the original published reduced list, using the
original frozen coefficient rows and original mismatch counter. -/
private theorem rec0_reduced_glides :
    ∀ d : Fin 8, ∀ s : Fin 20,
      (∀ t : Fin 8, lat_rec0.mis t.val d.val s.val = 0) ↔
        (d.val = 2 ∧ s.val = 5) ∨ (d.val = 6 ∧ s.val = 15) := by
  decide +kernel

private theorem rec1_reduced_glides :
    ∀ d : Fin 8, ∀ s : Fin 20,
      (∀ t : Fin 8, lat_rec1.mis t.val d.val s.val = 0) ↔
        (d.val = 2 ∧ s.val = 5) ∨ (d.val = 6 ∧ s.val = 15) := by
  decide +kernel

private theorem rec2_reduced_glides :
    ∀ d : Fin 8, ∀ s : Fin 48,
      (∀ t : Fin 8, lat_rec2.mis t.val d.val s.val = 0) ↔
        d.val = 4 ∧ s.val = 24 := by
  decide +kernel

private theorem p12m9_reduced_glides :
    ∀ d : Fin 12, ∀ s : Fin 9,
      ¬ (∀ t : Fin 12, lat_p12m9.mis t.val d.val s.val = 0) := by
  decide +kernel

/-- Complete coefficient-glide classification for rec0, with independent
natural time/spatial shifts, including zero shifts. -/
theorem rec0_coefficient_glide_iff (d s : Nat) :
    CoefficientGlide lat_rec0 d s ↔
      (d % 8 = 2 ∧ s % 20 = 5) ∨ (d % 8 = 6 ∧ s % 20 = 15) := by
  rw [coefficientGlide_iff_all_mis lat_rec0 (by decide) (by decide)
    rec0_shape.2.2.1 rec0_shape.2.2.2.1 d s, all_mis_mod_iff]
  exact rec0_reduced_glides ⟨d % 8, Nat.mod_lt _ (by decide)⟩
    ⟨s % 20, Nat.mod_lt _ (by decide)⟩

/-- Complete coefficient-glide classification for rec1. -/
theorem rec1_coefficient_glide_iff (d s : Nat) :
    CoefficientGlide lat_rec1 d s ↔
      (d % 8 = 2 ∧ s % 20 = 5) ∨ (d % 8 = 6 ∧ s % 20 = 15) := by
  rw [coefficientGlide_iff_all_mis lat_rec1 (by decide) (by decide)
    rec1_shape.2.2.1 rec1_shape.2.2.2.1 d s, all_mis_mod_iff]
  exact rec1_reduced_glides ⟨d % 8, Nat.mod_lt _ (by decide)⟩
    ⟨s % 20, Nat.mod_lt _ (by decide)⟩

/-- The independent rec2 glide exists at `(4,24)`, even though that spatial
shift is not the arithmetic-centre displacement at advance4. -/
theorem rec2_coefficient_glide_iff (d s : Nat) :
    CoefficientGlide lat_rec2 d s ↔ d % 8 = 4 ∧ s % 48 = 24 := by
  rw [coefficientGlide_iff_all_mis lat_rec2 (by decide) (by decide)
    rec2_shape.2.2.1 rec2_shape.2.2.2.1 d s, all_mis_mod_iff]
  exact rec2_reduced_glides ⟨d % 8, Nat.mod_lt _ (by decide)⟩
    ⟨s % 48, Nat.mod_lt _ (by decide)⟩

/-- The original p12/m9 lattice has no independent coefficient glide. -/
theorem p12m9_no_coefficient_glide (d s : Nat) :
    ¬ CoefficientGlide lat_p12m9 d s := by
  rw [coefficientGlide_iff_all_mis lat_p12m9 (by decide) (by decide)
    p12m9_shape.2.2.1 p12m9_shape.2.2.2.1 d s, all_mis_mod_iff]
  exact p12m9_reduced_glides ⟨d % 12, Nat.mod_lt _ (by decide)⟩
    ⟨s % 9, Nat.mod_lt _ (by decide)⟩

private theorem coefficientCarryGlide_coefficients (L : Lat) (d s : Nat)
    (h : CoefficientCarryGlide L d s) : CoefficientGlide L d s := by
  intro t ht j hj
  exact (h t ht j hj).1

private theorem coefficientCarryGlide_iff_of_classification
    (L : Lat) (hp : 0 < L.p) (hm : 0 < L.m)
    (hW : L.W.length = L.p) (hrows : ∀ r ∈ L.W, r.length = L.m)
    (hb : ∀ r ∈ L.W, ∀ x ∈ r, x ≤ 18)
    (hr : ∀ t, ∃ j, j < L.m ∧ (L.row t).getD j 0 ≠ 9)
    (d s : Nat) (R : Prop) (hclass : CoefficientGlide L d s ↔ R)
    (hclock : R → ∀ i, i < L.p →
      L.g.getD i 0 = L.g.getD ((i + d) % L.p) 0) :
    CoefficientCarryGlide L d s ↔ R := by
  constructor
  · intro h
    exact hclass.mp (coefficientCarryGlide_coefficients L d s h)
  · intro h t ht
    have hcoeff := hclass.mpr h
    have hsteady := steadyComplement_of_coefficients L hp hm hW hrows hb hr
      t d s (hcoeff t ht) (hclock h)
    intro j hj
    exact ⟨hsteady.1 j hj, hsteady.2.1 j hj⟩

/-- Complete rec0 coefficient-and-original-carry glide classification. -/
theorem rec0_coefficient_carry_glide_iff (d s : Nat) :
    CoefficientCarryGlide lat_rec0 d s ↔
      (d % 8 = 2 ∧ s % 20 = 5) ∨ (d % 8 = 6 ∧ s % 20 = 15) := by
  apply coefficientCarryGlide_iff_of_classification lat_rec0
    (by decide) (by decide) rec0_shape.2.2.1 rec0_shape.2.2.2.1
    rec0_shape.2.2.2.2.1 rec0_row_reset d s _
    (rec0_coefficient_glide_iff d s)
  intro h
  apply rec0_even_advance_preserves_overflow d
  rcases h with h | h <;> omega

/-- Complete rec1 coefficient-and-original-carry glide classification. -/
theorem rec1_coefficient_carry_glide_iff (d s : Nat) :
    CoefficientCarryGlide lat_rec1 d s ↔
      (d % 8 = 2 ∧ s % 20 = 5) ∨ (d % 8 = 6 ∧ s % 20 = 15) := by
  apply coefficientCarryGlide_iff_of_classification lat_rec1
    (by decide) (by decide) rec1_shape.2.2.1 rec1_shape.2.2.2.1
    rec1_shape.2.2.2.2.1 rec1_row_reset d s _
    (rec1_coefficient_glide_iff d s)
  intro h
  apply rec1_even_advance_preserves_overflow d
  rcases h with h | h <;> omega

/-- The rec2 independent glide also complements its literal two-pass carries. -/
theorem rec2_coefficient_carry_glide_iff (d s : Nat) :
    CoefficientCarryGlide lat_rec2 d s ↔ d % 8 = 4 ∧ s % 48 = 24 := by
  apply coefficientCarryGlide_iff_of_classification lat_rec2
    (by decide) (by decide) rec2_shape.2.2.1 rec2_shape.2.2.2.1
    rec2_shape.2.2.2.2.1 rec2_row_reset d s _
    (rec2_coefficient_glide_iff d s)
  intro h
  -- The original rec2 period and overflow word are definitionally those
  -- of rec0, so the already proved preservation theorem applies directly.
  exact rec0_even_advance_preserves_overflow d (by omega)

/-- No independent coefficient-and-carry glide exists for p12/m9. -/
theorem p12m9_no_coefficient_carry_glide (d s : Nat) :
    ¬ CoefficientCarryGlide lat_p12m9 d s := by
  intro h
  exact p12m9_no_coefficient_glide d s
    (coefficientCarryGlide_coefficients lat_p12m9 d s h)

#print axioms K1Twist.rec0_coefficient_glide_iff
#print axioms K1Twist.rec1_coefficient_glide_iff
#print axioms K1Twist.rec2_coefficient_glide_iff
#print axioms K1Twist.p12m9_no_coefficient_glide
#print axioms K1Twist.rec0_coefficient_carry_glide_iff
#print axioms K1Twist.rec1_coefficient_carry_glide_iff
#print axioms K1Twist.rec2_coefficient_carry_glide_iff
#print axioms K1Twist.p12m9_no_coefficient_carry_glide

end K1Twist
