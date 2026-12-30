import P196.Periodic.Bulk.BulkLinearCharges.Weights
import P196.Periodic.Bulk.BulkLinearCharges.Annihilator
import P196.Periodic.Bulk.BulkLinearCharges.Updates
import P196.DigitCarry.Census.SymmetricCarryCensus.Support

/-! An explicit complete duplicate-free list of all carry-free weight
vectors, whose exact length is the source's parity-dependent gcd. -/

namespace PaperBulkLinearCharges

def chargeWeights (b M m : Nat) : List (List Nat) :=
  (annihilatorSeeds M (periodCoefficient b m)).map (canonicalWeights b M m)

theorem chargeWeights_nodup (b M m : Nat) (hM : 0 < M) (hm : 0 < m) :
    (chargeWeights b M m).Nodup := by
  apply SymmetricCarryCensus.nodup_map_of_injOn _ _ (annihilatorSeeds_nodup M _ hM)
  intro z hz w hw he
  exact canonicalWeights_injective b M m z w hm
    ((mem_annihilatorSeeds M _ z hM).mp hz).1
    ((mem_annihilatorSeeds M _ w hM).mp hw).1 he

theorem mem_chargeWeights (b M m : Nat) (hb : 2 ≤ b) (hM : 0 < M) (hm : 0 < m)
    (w : List Nat) : w ∈ chargeWeights b M m ↔ ValidWeights b M m w := by
  constructor
  · intro hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    have hs := (mem_annihilatorSeeds M _ z hM).mp hz
    exact canonicalWeights_valid b M m z hM hm ((nat_seed_iff b M m z hb).mpr hs.2)
  · intro hw
    obtain ⟨z, hz, hs, he⟩ := (valid_weights_iff b M m w hM hm).mp hw
    apply List.mem_map.mpr
    exact ⟨z, (mem_annihilatorSeeds M _ z hM).mpr
      ⟨hz, (nat_seed_iff b M m z hb).mp hs⟩, he.symm⟩

theorem chargeWeights_length (b M m : Nat) :
    (chargeWeights b M m).length =
      if m % 2 = 0 then Nat.gcd M (b ^ 2 - 1) else Nat.gcd M (b - 1) := by
  rw [chargeWeights, List.length_map, annihilatorSeeds_length]
  unfold periodCoefficient
  split <;> rfl

theorem mem_chargeWeights_formal (b M m : Nat) (hb : 2 ≤ b) (hM : 0 < M) (hm : 0 < m)
    (w : List Nat) : w ∈ chargeWeights b M m ↔
      w.length = m ∧ (∀ x ∈ w, x < M) ∧ FormallyCarryFree b M m (asWeights w) := by
  rw [mem_chargeWeights b M m hb hM hm w]
  unfold ValidWeights
  rw [formally_free_iff b M m (asWeights w) hm]

/-- Literal cardinality certificate: the list has no duplicates, contains
exactly every canonical vector satisfying the universal independent-carry
condition, and has the displayed gcd length. -/
theorem exact_charge_count (b M m : Nat) (hb : 2 ≤ b) (hM : 2 ≤ M) (hm : 0 < m) :
    (chargeWeights b M m).Nodup ∧
    (∀ w, w ∈ chargeWeights b M m ↔ w.length = m ∧ (∀ x ∈ w, x < M) ∧
      FormallyCarryFree b M m (asWeights w)) ∧
    (chargeWeights b M m).length =
      if m % 2 = 0 then Nat.gcd M (b ^ 2 - 1) else Nat.gcd M (b - 1) :=
  ⟨chargeWeights_nodup b M m (by omega) hm,
    mem_chargeWeights_formal b M m hb (by omega) hm, chargeWeights_length b M m⟩

#print axioms chargeWeights_nodup
#print axioms mem_chargeWeights
#print axioms chargeWeights_length
#print axioms mem_chargeWeights_formal
#print axioms exact_charge_count

end PaperBulkLinearCharges
