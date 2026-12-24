import P196.UniformCapLeftTailDynamics.OpeningThirdLists
import P196.UniformCapGluing.LeftTail

/-! The actual phase-four collar supplies its existing shifted residue constraint.

Resource split of the reconstructed d84e3850 source after a compiler process
ended with signal 9 and no diagnostic. Mathematical statements and proof
bodies are unchanged; former private helpers use OpeningThirdInternal so
separate modules can reuse them. This split still requires Lean compilation
and official replay. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace OpeningThirdInternal

theorem opening_phase4_residue (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hwidth : 1≤(Q 0).length) :
    tail0 (Q 4)%9=5 := by
  have hw := returning_left_constant_width 0 Q h
  have hw4 : 1≤(Q 4).length := by
    rw [hw 4 (by decide)]
    exact hwidth
  have hne : Q 4≠[] := by intro he; simp [he] at hw4
  have hsplit := opening_split_last (Q 4) hne
  have hc4 := h 4 (by decide)
  change Accept (leftFrame (tableFrame 4) 1 5 10)
    (Q 4++[14,14]) (Q 5++[10,10]) at hc4
  rw [hsplit] at hc4
  have hc4' : Accept (leftFrame (tableFrame 4) 1 5 10)
      ((Q 4).dropLast++[tail0 (Q 4),14,14])
      (Q 5++List.replicate 2 (2*((14+14/10)%10))) := by
    simpa only [tail0,List.append_assoc,List.cons_append,List.nil_append,
      List.replicate_succ,List.replicate_zero] using hc4
  have hf := table_shape 4 (by decide)
  have hfields :
      (tableFrame 4).highLeft0.length=1 ∧
      (tableFrame 4).highLeft1.length=1 ∧
      (tableFrame 4).highRight0=[] ∧
      (tableFrame 4).targetLeft=[] ∧
      (tableFrame 4).targetRight.length=1 := by decide +kernel
  obtain ⟨hH0,hH1,hR0,hTL,hTR⟩ := hfields
  have hr := N76UniformCapGluing.LeftTail.shifted_accept_tail
    (leftFrame (tableFrame 4) 1 5 10) (Q 4).dropLast (Q 5) 14 (tail0 (Q 4))
    (by simp [N76UniformCapGluing.LeftTail.Six]) hf.lowIn rfl rfl rfl hH0 hH1
    (by simp only [leftFrame,hR0,List.length_nil,List.replicate_zero])
    (by simp only [leftFrame,hR0,List.length_nil,List.replicate_zero])
    hTL
    (by change List.replicate (tableFrame 4).targetRight.length 10=[10]; rw [hTR]; rfl)
    hc4'
  simpa only using hr.1

end OpeningThirdInternal

#print axioms OpeningThirdInternal.opening_phase4_residue
end UniformCapLeftTailDynamics
