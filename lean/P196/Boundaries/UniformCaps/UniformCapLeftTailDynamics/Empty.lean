import P196.Boundaries.UniformCaps.UniformCapAccounting.AutomaticWidth

/-! A returning left cap has positive width. The already established exact
width theorem is reused; the only new finite observation is that physical
phase five rejects the empty cap in every rotation of the six-cycle. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapAccounting N76UniformCapGluing N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem value_rotation_mod (t r : Nat) :
    uniformValue t (r%6) = uniformValue t r := by
  unfold uniformValue
  congr 1
  omega

theorem left_step_rotation_mod (t r : Nat) (Q Z : List Nat) :
    leftCapStep t (r%6) Q Z ↔ leftCapStep t r Q Z := by
  simp only [leftCapStep,uniformDigit,uniformCarry,value_rotation_mod]

private theorem empty_five_data : ∀ r : Fin 6,
    acceptB (leftFrame (tableFrame 5) (uniformCarry 5 r)
      (uniformDigit 5 r) (uniformValue 6 r))
      [uniformValue 5 r,uniformValue 5 r]
      [uniformValue 6 r,uniformValue 6 r] = false := by
  decide +kernel

/-- Physical phase five excludes an empty left-cap edge for every rotation. -/
theorem no_empty_left_step_five (r : Nat) : ¬ leftCapStep 5 r [] [] := by
  intro h
  have hm := (left_step_rotation_mod 5 r [] []).mpr h
  have hb := (acceptB_iff _ _ _).mpr hm
  have hf := empty_five_data ⟨r%6,Nat.mod_lt _ (by decide)⟩
  change acceptB (leftFrame (tableFrame 5) (uniformCarry 5 (r%6))
    (uniformDigit 5 (r%6)) (uniformValue 6 (r%6)))
    [uniformValue 5 (r%6),uniformValue 5 (r%6)]
    [uniformValue 6 (r%6),uniformValue 6 (r%6)] = true at hb
  rw [hf] at hb
  contradiction

/-- No extra constant-width or nonempty assumption is needed. -/
theorem returning_left_root_ne_nil (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) : Q 0 ≠ [] := by
  intro hz
  have hw := returning_left_constant_width r Q h
  have h5 : Q 5=[] := List.length_eq_zero_iff.mp (by simpa [hz] using hw 5 (by decide))
  have h6 : Q 6=[] := List.length_eq_zero_iff.mp (by simpa [hz] using hw 6 (by decide))
  have he := h 5 (by decide)
  change leftCapStep 5 r (Q 5) (Q 6) at he
  rw [h5,h6] at he
  exact no_empty_left_step_five r he

/-- Every one of the 228 actual rows of a returned left cap is nonempty. -/
theorem returning_left_ne_nil (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (t : Nat) (ht : t<228) : Q t ≠ [] := by
  intro hz
  have hw := returning_left_constant_width r Q h t ht
  have h0 : Q 0=[] := List.length_eq_zero_iff.mp (by simpa [hz] using hw.symm)
  exact returning_left_root_ne_nil r Q h h0

theorem returning_left_width_pos (r : Nat) (Q : Nat → List Nat)
    (h : ReturningLeftCap r Q) (t : Nat) (ht : t<228) : 0 < (Q t).length := by
  have hn := returning_left_ne_nil r Q h t ht
  have hz : (Q t).length ≠ 0 := by
    intro hl
    exact hn (List.length_eq_zero_iff.mp hl)
  omega

#print axioms left_step_rotation_mod
#print axioms no_empty_left_step_five
#print axioms returning_left_root_ne_nil
#print axioms returning_left_ne_nil
#print axioms returning_left_width_pos
end UniformCapLeftTailDynamics
