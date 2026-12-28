import P196.W20ScalarT240.Terminal17ElevenEightSelectedAlgebra

namespace W20ScalarT240.Terminal17ElevenClosed
open Terminal76Boundary
open Terminal17ElevenEarlySixth Terminal17ElevenEightSelected
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def PortGate (i : Fin 2) (y : Fin 19) (e b : Fin 2) : Prop :=
  (y.val+e.val)/10=1-i.val →
  (Terminal17ElevenEarlySixth.row15 i y e b).getD 6 0=6 →
  ((Terminal17ElevenEarlySixth.row14 i y e).getD 6 0+b.val)%10≤1

private noncomputable instance (i : Fin 2) (y : Fin 19) (e b : Fin 2) :
    Decidable (PortGate i y e b) := by
  unfold PortGate
  infer_instance

private theorem zero_port : ∀ y : Fin 19, ∀ e b : Fin 2, PortGate 0 y e b := by
  decide +kernel

private theorem one_port : ∀ y : Fin 19, ∀ e b : Fin 2, PortGate 1 y e b := by
  decide +kernel

theorem phase14_seventh_high_small (i : Fin 2) (y : Fin 19) (e b : Fin 2)
    (gate13 : (y.val+e.val)/10=1-i.val)
    (six15 : (Terminal17ElevenEarlySixth.row15 i y e b).getD 6 0=6) :
    ((Terminal17ElevenEarlySixth.row14 i y e).getD 6 0+b.val)%10≤1 := by
  rcases i with ⟨i,hi⟩
  have alternatives : i=0 ∨ i=1 := by omega
  rcases alternatives with rfl | rfl
  · exact zero_port y e b gate13 six15
  · exact one_port y e b gate13 six15

theorem phase15_eighth_image (n c : Nat) :
    (step 15 [8,11,6,11,13,11,6,n] c).getD 7 0=n%10+(n+c)%10 := by
  rfl

theorem phase16_eighth_small (n c v : Nat)
    (hn : n≤10) (hc : c≤1) (gate15 : (n+c)/10=1)
    (image : v=n%10+(n+c)%10) : v=0 ∨ v=1 ∨ v=9 := by
  omega

theorem phase17_seventh_small (v c : Nat)
    (cover : v=0 ∨ v=1 ∨ v=9) (hc : c≤1) :
    (v+1)%10+4+(v+c)/10≤6 := by
  rcases cover with rfl | rfl | rfl <;> omega

theorem four_sevenths_lower (z a u : Nat) (h : EightSevenths z a u) : 10≤z := by
  rcases h with h | h | h | h <;> omega

#print axioms phase14_seventh_high_small
#print axioms phase15_eighth_image
#print axioms phase16_eighth_small
#print axioms phase17_seventh_small
#print axioms four_sevenths_lower
end W20ScalarT240.Terminal17ElevenClosed
