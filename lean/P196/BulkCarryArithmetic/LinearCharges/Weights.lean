import P196.BulkCarryArithmetic.LinearCharges.Classification

/-! Canonical residue vectors and the parity-dependent integer
annihilator. These bridges make the exact gcd count a count of weights. -/

namespace PaperBulkLinearCharges

def periodCoefficient (b m : Nat) : Nat := if m % 2 = 0 then b ^ 2 - 1 else b - 1

theorem coefficient_annihilator (M s z : Nat) (hs : 1 ≤ s) :
    Cong M ((s : Int) * z) z ↔ M ∣ (s - 1) * z := by
  have he : (((s - 1) * z : Nat) : Int) = (s : Int) * z - z := by
    rw [Int.natCast_mul, Int.ofNat_sub hs, Int.sub_mul]
    simp only [Int.natCast_one, Int.one_mul]
  unfold Cong
  rw [← he, Int.ofNat_dvd]

theorem nat_seed_iff (b M m z : Nat) (hb : 2 ≤ b) :
    Seed b M m z ↔ M ∣ periodCoefficient b m * z := by
  rw [seed_parity_iff]
  by_cases he : m % 2 = 0
  · simp only [if_pos he, periodCoefficient]
    rw [← Int.natCast_pow]
    exact coefficient_annihilator M (b ^ 2) z (Nat.pow_pos (by omega))
  · simp only [if_neg he, periodCoefficient]
    exact coefficient_annihilator M b z (by omega)

def canonicalWeights (b M m z : Nat) : List Nat :=
  (List.range m).map (fun i => (b ^ i * z) % M)

def asWeights (w : List Nat) (i : Nat) : Int := w.getD i 0

def ValidWeights (b M m : Nat) (w : List Nat) : Prop :=
  w.length = m ∧ (∀ x ∈ w, x < M) ∧ Cancellation b M m (asWeights w)

theorem canonicalWeights_length (b M m z : Nat) : (canonicalWeights b M m z).length = m := by
  simp [canonicalWeights]

theorem canonicalWeights_getD (b M m z i : Nat) (hi : i < m) :
    (canonicalWeights b M m z).getD i 0 = (b ^ i * z) % M := by
  simp only [canonicalWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
  rfl

theorem canonicalWeights_bound (b M m z : Nat) (hM : 0 < M) :
    ∀ x ∈ canonicalWeights b M m z, x < M := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ hM

theorem canonicalWeights_zero (b M m z : Nat) (hm : 0 < m) (hz : z < M) :
    (canonicalWeights b M m z).getD 0 0 = z := by
  rw [canonicalWeights_getD b M m z 0 hm]
  simp only [Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt hz]

theorem canonicalWeights_geometric (b M m z i : Nat) (hi : i < m) :
    Cong M (asWeights (canonicalWeights b M m z) i) ((b : Int) ^ i * z) := by
  unfold asWeights
  rw [canonicalWeights_getD b M m z i hi, Int.ofNat_emod, Int.natCast_mul, Int.natCast_pow]
  exact cong_mod _ _

theorem canonicalWeights_valid (b M m z : Nat) (hM : 0 < M) (hm : 0 < m)
    (hz : Seed b M m z) : ValidWeights b M m (canonicalWeights b M m z) := by
  refine ⟨canonicalWeights_length b M m z, canonicalWeights_bound b M m z hM, ?_⟩
  apply cancellation_of_geometric hm
  exact ⟨canonicalWeights_geometric b M m z, hz⟩

theorem getD_bound (M : Nat) (w : List Nat) (hw : ∀ x ∈ w, x < M)
    (i : Nat) (hi : i < w.length) : w.getD i 0 < M := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hw _ (List.getElem_mem hi)

private theorem getD_value (w : List Nat) (i : Nat) (hi : i < w.length) :
    w.getD i 0 = w[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem valid_weights_shape (b M m : Nat) (w : List Nat) (hm : 0 < m)
    (h : ValidWeights b M m w) :
    w = canonicalWeights b M m (w.getD 0 0) := by
  have hlen := h.1
  have hg := geometric_of_cancellation hm h.2.2
  apply List.ext_getElem (h.1.trans (canonicalWeights_length _ _ _ _).symm)
  intro i hi hj
  have him : i < m := by omega
  have hw := hg.1 i him
  have hc := canonicalWeights_geometric b M m (w.getD 0 0) i him
  have he := hw.trans hc.symm
  have hwbound := getD_bound M w h.2.1 i hi
  have hc_bound : (canonicalWeights b M m (w.getD 0 0)).getD i 0 < M := by
    rw [canonicalWeights_getD _ _ _ _ _ him]
    exact Nat.mod_lt _ (by have hh := getD_bound M w h.2.1 0 (by omega); omega)
  have heq := he.eq_of_bounds (by unfold asWeights; omega) (by unfold asWeights; omega)
  have hn := Int.ofNat_inj.mp heq
  have hwi : w.getD i 0 = w[i] := getD_value w i hi
  have hci : (canonicalWeights b M m (w.getD 0 0)).getD i 0 =
      (canonicalWeights b M m (w.getD 0 0))[i] := getD_value _ _ hj
  change w.getD i 0 = (canonicalWeights b M m (w.getD 0 0)).getD i 0 at hn
  rwa [hwi, hci] at hn

theorem valid_weights_iff (b M m : Nat) (w : List Nat) (hM : 0 < M) (hm : 0 < m) :
    ValidWeights b M m w ↔
      ∃ z, z < M ∧ Seed b M m z ∧ w = canonicalWeights b M m z := by
  constructor
  · intro h
    have hlen := h.1
    refine ⟨w.getD 0 0, getD_bound M w h.2.1 0 (by omega), ?_, valid_weights_shape b M m w hm h⟩
    exact (geometric_of_cancellation hm h.2.2).2
  · rintro ⟨z, _, hz, rfl⟩
    exact canonicalWeights_valid b M m z hM hm hz

theorem canonicalWeights_injective (b M m z w : Nat) (hm : 0 < m)
    (hz : z < M) (hw : w < M) (he : canonicalWeights b M m z = canonicalWeights b M m w) : z = w := by
  have hh := congrArg (fun xs : List Nat => xs.getD 0 0) he
  dsimp only at hh
  rwa [canonicalWeights_zero b M m z hm hz, canonicalWeights_zero b M m w hm hw] at hh

#print axioms nat_seed_iff
#print axioms canonicalWeights_valid
#print axioms valid_weights_shape
#print axioms valid_weights_iff
#print axioms canonicalWeights_injective

end PaperBulkLinearCharges
