import P196.Boundaries.Seam228.SpatialThreeBulk.MassOffset
import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.FrameMass
import Lean

/-! Modulo-nine mass of arbitrary finite RIGHT caps in the actual original
clock. The generic normalization balance retains both actual exit carries.
The already verified physical field table is reused, and the nonconstant
three-cell collar contributes zero modulo nine. -/
namespace N228SpatialThreeBulk
open N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Expose the existing private physical-field certificate from Phase.
This proof references its existing kernel declaration; it does not repeat
the finite76-frame calculation. -/
theorem actual_right_fields (t : Nat) :
    N76UniformCapAccounting.RightFields (tableFrame (t%76)) := by
  have hf : ∀ i : Fin 76,
      N76UniformCapAccounting.RightFields (tableFrame i.val) := by
    run_tac
      let n := Lean.mkPrivateNameCore `P196.Boundaries.UniformCaps.UniformCapAccounting.Phase
        `N76UniformCapAccounting.table_right_fields
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))
  exact hf ⟨t%76,Nat.mod_lt _ (by decide)⟩

private theorem checked_word_mass : ∀ t : Fin 114, ∀ s : Fin 3,
    (word t.val s.val).sum%9=0 := by
  decide +kernel

theorem word_sum_mod9 (t s : Nat) : (word t s).sum%9=0 := by
  have he := checked_word_mass ⟨t%114,Nat.mod_lt _ (by decide)⟩
    ⟨s%3,Nat.mod_lt _ (by decide)⟩
  simpa only [word,cell,Nat.add_mod,Nat.mod_mod] using he

/-- A complete physical RIGHT transition forces this recurrence for its
free finite words. No supplied or relaxed carry trace is used. -/
theorem right_mass_mod9 (t s : Nat) (R Z : List Nat)
    (h : Accept (rightFrameAt t s) (word t s++R) (word (t+1) s++Z)) :
    (Z.sum:Int)%9=(2*(R.sum:Int)+rightMassOffset t s)%9 := by
  let f := tableFrame (t%76)
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hR : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right (word t s) hx)
  have hh : exitCarry (word t s++R).reverse f.highIn=highIn t s :=
    (tile t s).right_exit R _ hR hf.highIn
  have hc : lowIn t s≤1 := (actual_bulk_facts t s).2.2.1
  have he := PeriodicCapGluing.Mass.right_frame_mod9 f
    (word t s++R) (word (t+1) s++Z)
    (lowIn t s) (highIn t s) (highDigit t (s+2)) (cell (t+1) (s+2))
    hf (actual_right_fields t) hc hh
    (by simpa only [right_frame_formula] using h)
  have hw := word_sum_mod9 t s
  have hv := word_sum_mod9 (t+1) s
  simp only [Agent2Exterior.sum_append,Int.ofNat_add] at he
  unfold PeriodicCapGluing.Mass.frameOffset at he
  dsimp only [rightMassOffset]
  dsimp only [f] at he
  omega

#print axioms actual_right_fields
#print axioms word_sum_mod9
#print axioms right_mass_mod9
end N228SpatialThreeBulk

