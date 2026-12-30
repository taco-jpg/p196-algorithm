import P196.Direct196Nongrowth.Earlier100AntecedentObstruction

/-! Bind the four-generation obstruction to every supplied canonical row
of the actual196 orbit at age at least four. Width and finite maps are
derived from representation and uniqueness; inactive tails are untouched. -/
namespace P196.Direct196Nongrowth.Earlier100AntecedentActual196
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Earlier100AntecedentObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

theorem actual196_after_four_no_prefix_fourteen_eight_nine
    (t L : Nat) (d : Nat → Nat) (ht : 4 ≤ t)
    (hd : Canonical (orbit 196 t) d L) :
    ¬ Prefix (columnSum d L) L 14 8 9 := by
  obtain ⟨f, N, hf⟩ := canonical_exists (orbit 196 (t - 4))
    (orbit_positive 196 (by decide) (t - 4))
  let u := columnSum f N
  obtain ⟨e, he, hm⟩ := iterPairs_representation (orbit 196 (t - 4)) f u N 4 hf
    (fun _ _ => rfl)
  have hTime : orbit (orbit 196 (t - 4)) 4 = orbit 196 t := by
    rw [← LychrelCertificates.orbit_add, show t - 4 + 4 = t by omega]
  rw [hTime] at he
  obtain ⟨hWidth, hSame⟩ := canonical_columns_agree (orbit 196 t) e d
    (iterPairs u N 4).1 L he hd
  have hMap : ∀ i, i < (iterPairs u N 4).1 →
      (iterPairs u N 4).2 i = columnSum d L i := by
    intro i hi
    exact (hm i hi).symm.trans (hSame i hi)
  intro hp
  apply no_four_step_prefix_fourteen_eight_nine u N
    (NormalizationBridge.canonical_admissible _ _ _ hf)
  exact (prefix_transport (iterPairs u N 4).2 (columnSum d L)
    (iterPairs u N 4).1 L 14 8 9 hWidth hMap).mpr hp

#print axioms actual196_after_four_no_prefix_fourteen_eight_nine
end P196.Direct196Nongrowth.Earlier100AntecedentActual196
