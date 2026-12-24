import P196.N228SpatialEightB.Covariance
import P196.N228SpatialEightB.Width
import P196.N228SpatialEightB.Peeling

/-! Reduction of the exact physical all-width obligations to cuts0,1,2,3.
The other four cuts are reached by reindexing all independent228 rows.
No equality between cap words114 steps apart is introduced. -/
namespace N228SpatialEightB
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem bulkHead228_mod8 (R : Nat → List Nat) (s : Nat) :
    BulkHead228 R (s%8) ↔ BulkHead228 R s := by
  constructor <;> intro h t ht <;>
    simpa only [cell_mod8] using h t ht

theorem bulkHead228_of_time114 (R : Nat → List Nat) (s : Nat)
    (h : BulkHead228 (shiftRight114 R) (s+4)) : BulkHead228 R s := by
  intro t ht
  have hh := h ((t+114)%228) (Nat.mod_lt _ (by decide))
  have hm : (((t+114)%228)+114)%228=t := by omega
  have hc : cell ((t+114)%228) (s+4)=cell t s := by
    rw [cell_mod228,cell_time114]
    change cell t (s+8)=cell t s
    exact cell_eight t s
  simpa only [shiftRight114,hm,hc] using hh

theorem rightCaps228_short_allCuts
    (hshort : ∀ (R : Nat → List Nat) (s : Nat), s<4 →
      RightCaps228 R s → (R 0).length<8 → False) :
    ∀ (R : Nat → List Nat) (s : Nat),
      RightCaps228 R s → (R 0).length<8 → False := by
  intro R s h hn
  let k := s%8
  have hk : k<8 := Nat.mod_lt _ (by decide)
  have hc : RightCaps228 R k := (rightCaps228_mod8 R s).mpr h
  by_cases hsmall : k<4
  · exact hshort R k hsmall hc hn
  · have hs : (k+4)%8=k-4 := by omega
    have hp : RightCaps228 (shiftRight114 R) (k-4) := by
      rw [←hs]
      exact (rightCaps228_mod8 _ _).mpr (rightCaps228_time114 R k hc)
    have hl : (shiftRight114 R 0).length=(R 0).length := by
      change (R 114).length=(R 0).length
      exact rightCaps228_constant_width R k hc 114 (by decide)
    exact hshort (shiftRight114 R) (k-4) (by omega) hp (by omega)

theorem rightCaps228_bulkHead_allCuts
    (hforce : ∀ (R : Nat → List Nat) (s : Nat), s<4 →
      RightCaps228 R s → 8≤(R 0).length → BulkHead228 R s) :
    ∀ (R : Nat → List Nat) (s : Nat),
      RightCaps228 R s → 8≤(R 0).length → BulkHead228 R s := by
  intro R s h hn
  let k := s%8
  have hk : k<8 := Nat.mod_lt _ (by decide)
  have hc : RightCaps228 R k := (rightCaps228_mod8 R s).mpr h
  apply (bulkHead228_mod8 R s).mp
  change BulkHead228 R k
  by_cases hsmall : k<4
  · exact hforce R k hsmall hc hn
  · have hs : (k+4)%8=k-4 := by omega
    have hp : RightCaps228 (shiftRight114 R) (k-4) := by
      rw [←hs]
      exact (rightCaps228_mod8 _ _).mpr (rightCaps228_time114 R k hc)
    have hl : (shiftRight114 R 0).length=(R 0).length := by
      change (R 114).length=(R 0).length
      exact rightCaps228_constant_width R k hc 114 (by decide)
    have hf := hforce (shiftRight114 R) (k-4) (by omega) hp (by omega)
    have hf' : BulkHead228 (shiftRight114 R) (k+4) := by
      apply (bulkHead228_mod8 _ _).mp
      simpa only [hs] using hf
    exact bulkHead228_of_time114 R k hf'

/-- All-width exclusion follows from the two finite obligations at exactly
four cut representatives. Both obligations remain explicit hypotheses. -/
theorem no_right_caps228_of_four_cuts
    (hshort : ∀ (R : Nat → List Nat) (s : Nat), s<4 →
      RightCaps228 R s → (R 0).length<8 → False)
    (hforce : ∀ (R : Nat → List Nat) (s : Nat), s<4 →
      RightCaps228 R s → 8≤(R 0).length → BulkHead228 R s) :
    ∀ (R : Nat → List Nat) (s : Nat), ¬RightCaps228 R s :=
  no_right_caps228_of_peeling (rightCaps228_short_allCuts hshort)
    (rightCaps228_bulkHead_allCuts hforce)

#print axioms bulkHead228_of_time114
#print axioms rightCaps228_short_allCuts
#print axioms rightCaps228_bulkHead_allCuts
#print axioms no_right_caps228_of_four_cuts
end N228SpatialEightB
