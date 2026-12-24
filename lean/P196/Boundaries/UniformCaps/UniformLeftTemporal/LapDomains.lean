import P196.Boundaries.UniformCaps.UniformLeftTemporal.PhysicalDomains
import P196.Boundaries.UniformCaps.UniformCapSymmetry.Rephase

/-! Necessary root-pair constraints at all three independent lap roots.
The existing canonical whole-lap rotation supplies the reindexing proof.
No equality between the physical rows at0,76,152 is assumed. -/
namespace N76UniformLeftTemporal
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTailDomains N76UniformCapSymmetry
open N228Construction.Rotation
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem returning_iff_canonical_left (r : Nat) (Q : Nat → List Nat) :
    ReturningLeftCap r Q ↔ LeftCaps228 Q r := by
  constructor <;> intro h t ht
  · simpa only [leftCapStep,value_eq,carry_eq,digit_eq,
      Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht
  · simpa only [leftCapStep,value_eq,carry_eq,digit_eq,
      Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht

/-- Each actual lap-root row has the necessary domain at its own shifted
scalar rotation. All228 physical rows remain independent. -/
theorem returning_left_lap_root_domain (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (hw : 3≤(Q 0).length) (j : Fin 3) :
    RootDomain ((r+76*j.val)%6)
      (tail1 (Q (76*j.val))) (tail0 (Q (76*j.val))) := by
  let s : Fin 6 := ⟨(r+76*j.val)%6,Nat.mod_lt _ (by decide)⟩
  have hj : 76*j.val<228 := by have hb:=j.isLt; omega
  have hc := left_caps_rotateLaps Q r j ((returning_iff_canonical_left r Q).mp h)
  have hr : ReturningLeftCap s.val (rotateLaps Q j) :=
    (returning_iff_canonical_left s.val (rotateLaps Q j)).mpr hc
  have hwr : 3≤((rotateLaps Q j) 0).length := by
    simp only [rotateLaps,Nat.zero_add,Nat.mod_eq_of_lt hj]
    rw [returning_left_constant_width r Q h (76*j.val) hj]
    exact hw
  have hd := returning_left_root_domain s (rotateLaps Q j) hr hwr
  simpa only [rotateLaps,Nat.zero_add,Nat.mod_eq_of_lt hj] using hd

/-- The forced last coefficient is the original stream's own scalar value
at that lap root, as supplied by the established scalar rephasing lemma. -/
theorem returning_left_lap_columns (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (hw : 3≤(Q 0).length) (j : Fin 3) :
    tail0 (Q (76*j.val))=sixValue r (76*j.val) ∧
    tail1 (Q (76*j.val))∈rootColumns ((r+76*j.val)%6) := by
  have hd := returning_left_lap_root_domain r Q h hw j
  have hj : 76*j.val<228 := by have hb:=j.isLt; omega
  have hv := sixValue_lap r j 0
  simp only [Nat.zero_add,Nat.mod_eq_of_lt hj] at hv
  exact ⟨hd.1.trans hv.symm,hd.2⟩

/-- The canonical finite-row checker inherits all three lap-root domains. -/
theorem checked_left_lap_root_domain (r : Nat) (rows : List (List Nat))
    (h : leftRowsB r rows=true) (hw : 3≤(rowFn rows 0).length) (j : Fin 3) :
    RootDomain ((r+76*j.val)%6)
      (tail1 (rowFn rows (76*j.val))) (tail0 (rowFn rows (76*j.val))) := by
  exact returning_left_lap_root_domain r (rowFn rows)
    (returning_left_of_checked r rows h) hw j

#print axioms returning_left_lap_root_domain
#print axioms returning_left_lap_columns
#print axioms checked_left_lap_root_domain
end N76UniformLeftTemporal
