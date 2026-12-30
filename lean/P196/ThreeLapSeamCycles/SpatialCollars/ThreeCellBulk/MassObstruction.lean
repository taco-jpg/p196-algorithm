import P196.ThreeLapSeamCycles.SpatialCollars.ThreeCellBulk.Mass
import P196.ThreeLapSeamCycles.SpatialCollars.ThreeCellBulk.MassForecast
import P196.ThreeLapSeamCycles.SpatialCollars.ThreeCellBulk.Rotation

/-! All finite RIGHT caps are excluded for this bulk at the exact228 return.
This is a theorem about the stated original-clock cap family, not a
resolution of P196 and not an exclusion of every longer return period. -/
namespace N228SpatialThreeBulk
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem no_right_caps228_canonical (R : Nat → List Nat) (s : Fin 3) :
    ¬ RightCaps228 R s.val := by
  intro h
  let M : Nat → Int := fun t => ((R (t%228)).sum:Int)
  apply mass_recurrence_no_return s M
  · intro t ht
    have he := right_mass_mod9 t s.val (R t) (R ((t+1)%228)) (h t ht)
    simpa only [M,Nat.mod_eq_of_lt ht] using he
  · rfl

/-- No width, nonemptiness, phase pin, or half-period assumption is made. -/
theorem no_right_caps228 (R : Nat → List Nat) (s : Nat) :
    ¬ RightCaps228 R s := by
  intro h
  have hc : s%3=(s%3)%3 := by omega
  have he := (rightCaps228_cut_congr R s (s%3) hc).mp h
  exact no_right_caps228_canonical R ⟨s%3,Nat.mod_lt _ (by decide)⟩ he

theorem no_independent_cap_pair228
    (P R : Nat → List Nat) (s r : Nat) :
    ¬ (LeftCaps228 P s ∧ RightCaps228 R r) := by
  intro h
  exact no_right_caps228 R r h.2

theorem no_checked_cap_data (s : Nat) (left right : List (List Nat)) :
    capsB s left right ≠ true := by
  intro h
  have hr := (PeriodicCapGluing.ResetTiles.capsB_sound
    (fun t=>tile t s) left right h).2
  exact no_right_caps228 (fun t=>right.getD t []) s hr

#print axioms no_right_caps228_canonical
#print axioms no_right_caps228
#print axioms no_independent_cap_pair228
#print axioms no_checked_cap_data
end N228SpatialThreeBulk
