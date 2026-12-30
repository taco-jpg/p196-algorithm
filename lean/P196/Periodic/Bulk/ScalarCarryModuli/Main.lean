import P196.Periodic.Bulk.ScalarCarryModuli.Certificates
import P196.Periodic.Bulk.ScalarCarryModuli.Arithmetic

/-! Complete all-modulus scalar classification for the literal rec2 rows.
There is no finite modulus bound or assumed determinant consequence. -/

namespace PaperScalarCarryModuli

def ScalarCorrection (M α : Int) : Prop := ∀ t, t < 8 → M ∣ Q t + α * D t

theorem scalar_correction_iff (M α : Int) :
    ScalarCorrection M α ↔ M ∣ 99 ∧ M ∣ α := by
  constructor
  · intro h
    have hm01 : M ∣ minor 0 1 := Arithmetic.scalar_minor M α _ _ _ _
      (h 0 (by decide)) (h 1 (by decide))
    have hm12 : M ∣ minor 1 2 := Arithmetic.scalar_minor M α _ _ _ _
      (h 1 (by decide)) (h 2 (by decide))
    have hm99 : M ∣ 99 := by
      have hh := Arithmetic.dvd_linear_combination M _ _
        minorCoefficient0 minorCoefficient1 hm01 hm12
      rwa [minor_bezout] at hh
    have hcarry (t : Nat) (ht : t < 8) : M ∣ α * D t := by
      exact (Int.dvd_add_right (Int.dvd_trans hm99 (charge_divisible t ht))).mp (h t ht)
    exact ⟨hm99, Arithmetic.scalar_from_bezout M α (D 0) (D 2)
      carryCoefficient0 carryCoefficient2 (hcarry 0 (by decide))
      (hcarry 2 (by decide)) carry_bezout⟩
  · rintro ⟨hm, hα⟩ t ht
    exact Int.dvd_add (Int.dvd_trans hm (charge_divisible t ht))
      (Int.dvd_trans hα (Int.dvd_mul_right α (D t)))

theorem scalar_exists_iff (M : Int) : (∃ α, ScalarCorrection M α) ↔ M ∣ 99 := by
  constructor
  · rintro ⟨α, h⟩
    exact ((scalar_correction_iff M α).mp h).1
  · intro h
    exact ⟨0, (scalar_correction_iff M 0).mpr ⟨h, Int.dvd_zero M⟩⟩

/-- In canonical residue notation the only possible scalar is literally
the zero residue, not merely one arbitrary chosen integer representative. -/
theorem residue_correction_iff (M : Nat) (α : Fin M) :
    ScalarCorrection M α.val ↔ M ∣ 99 ∧ α.val = 0 := by
  rw [scalar_correction_iff]
  constructor
  · rintro ⟨hm, hα⟩
    have hd : M ∣ α.val := Int.ofNat_dvd.mp hα
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mod_eq_of_lt α.isLt] at hz
    exact ⟨Int.ofNat_dvd.mp hm, hz⟩
  · rintro ⟨hm, hα⟩
    exact ⟨Int.ofNat_dvd.mpr hm, by rw [hα]; exact Int.dvd_zero _⟩

theorem all_moduli (M : Nat) (hM : 2 ≤ M) :
    (∃ α : Fin M, ScalarCorrection M α.val) ↔ M ∣ 99 := by
  constructor
  · rintro ⟨α, h⟩
    exact ((residue_correction_iff M α).mp h).1
  · intro h
    exact ⟨⟨0, by omega⟩, (residue_correction_iff M ⟨0, by omega⟩).mpr ⟨h, rfl⟩⟩

theorem actual_descendingRow (t : Nat) (ht : t < 8) (d : List Int)
    (hlen : d.length = 48) (hd : DescendingCarry (row t) (fun j => d.getD j 0)) :
    d = descendingRow t := by
  apply List.ext_getElem (hlen.trans (descendingRow_length t).symm)
  intro j hj hk
  have hh := rec2_unique_descending t ht (fun j => d.getD j 0) hd j (by omega)
  simpa only [descending, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk, Option.getD_some] using hh

/-- The public actual-carry form accepts any binary cyclic descending
carry solution on each source row. Uniqueness identifies it internally. -/
theorem actual_correction_iff (M α : Int) (d : Nat → List Int)
    (hd : ∀ t, t < 8 → (d t).length = 48 ∧
      DescendingCarry (row t) (fun j => (d t).getD j 0)) :
    (∀ t, t < 8 → M ∣ Q t + α * K1Charges.charge (d t)) ↔ M ∣ 99 ∧ M ∣ α := by
  have he (t : Nat) (ht : t < 8) : d t = descendingRow t :=
    actual_descendingRow t ht (d t) (hd t ht).1 (hd t ht).2
  constructor
  · intro h
    apply (scalar_correction_iff M α).mp
    intro t ht
    have hh := h t ht
    rwa [he t ht] at hh
  · intro h t ht
    rw [he t ht]
    exact ((scalar_correction_iff M α).mpr h) t ht

theorem actual_scalar_zero (M α : Int) (d : Nat → List Int)
    (hd : ∀ t, t < 8 → (d t).length = 48 ∧
      DescendingCarry (row t) (fun j => (d t).getD j 0))
    (h : ∀ t, t < 8 → M ∣ Q t + α * K1Charges.charge (d t)) : α % M = 0 :=
  Int.emod_eq_zero_of_dvd (((actual_correction_iff M α d hd).mp h).2)

#print axioms scalar_correction_iff
#print axioms scalar_exists_iff
#print axioms residue_correction_iff
#print axioms all_moduli
#print axioms actual_descendingRow
#print axioms actual_correction_iff
#print axioms actual_scalar_zero

end PaperScalarCarryModuli
