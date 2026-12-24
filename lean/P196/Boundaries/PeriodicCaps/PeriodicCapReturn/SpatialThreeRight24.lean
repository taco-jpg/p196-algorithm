import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.Caps
import P196.Boundaries.Seam228.SpatialThreeBulk.Caps

/-! A literal witness-validation interface for one finite synthesis domain:
all 684 original RIGHT rows, spatial cut 2, and free width 24. The existing
full rightRowsB checker is reused without changing any physical frame,
carry, boundary guard or final-to-first edge. This source contains no
candidate rows, solver result, exclusion or all-time existence conclusion. -/
namespace PeriodicCapReturn.SpatialThreeRight24

set_option autoImplicit false
set_option Elab.async false

/-- The exact complete physical checker and all 684 explicit width checks. -/
def check (rows : List (List Nat)) : Bool :=
  PeriodicCapReturn.rightRowsB 684 (fun t=>N228SpatialThreeBulk.tile t 2) rows &&
    (List.range 684).all (fun t=>decide ((rows.getD t []).length=24))

/-- A true literal result supplies the original RIGHT cap, its complete
row count, and every declared free-row width. No external solver is trusted. -/
theorem check_sound (rows : List (List Nat)) (h : check rows=true) :
    rows.length=684 ∧
      PeriodicCapReturn.RightCaps 684 (fun t=>N228SpatialThreeBulk.tile t 2)
        (fun t=>rows.getD t []) ∧
      ∀ t, t<684 → (rows.getD t []).length=24 := by
  have hh := h
  simp only [check,PeriodicCapReturn.rightRowsB,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] at hh
  refine ⟨hh.1.1,?_,?_⟩
  · intro t ht
    exact (N76UniformCapGluing.acceptB_iff _ _ _).mp
      (hh.1.2 t (List.mem_range.mpr ht))
  · intro t ht
    exact hh.2 t (List.mem_range.mpr ht)

theorem checked_right_cap (rows : List (List Nat)) (h : check rows=true) :
    PeriodicCapReturn.RightCaps 684 (fun t=>N228SpatialThreeBulk.tile t 2)
      (fun t=>rows.getD t []) :=
  (check_sound rows h).2.1

theorem checked_width (rows : List (List Nat)) (h : check rows=true)
    (t : Nat) (ht : t<684) : (rows.getD t []).length=24 :=
  (check_sound rows h).2.2 t ht

#print axioms check_sound
#print axioms checked_right_cap
#print axioms checked_width

end PeriodicCapReturn.SpatialThreeRight24
