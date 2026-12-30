import P196.W20ScalarT240.Terminal73ElevenIncomingAlgebra

namespace W20ScalarT240.Terminal73ElevenShiftedRefined
open Terminal76Boundary Terminal73ElevenIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Both obstructions are attached to the same actual rows in the companion
file. The entire earlier Gate is retained. -/
def Safe (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  (w.val∈[4,9] → c.val=0) ∧
  ¬((row78 w a b c d e).getD 2 0=9 ∧ f.val=1 ∧ g.val=1)

def Refined (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  (c.val=0 ∧ (row78 w a b c d e).getD 2 0∈[6,15] ∧
    (row80 w a b c d e f g).getD 2 0=1) ∨
  (c.val=1 ∧ w.val∈[3,8] ∧ (row78 w a b c d e).getD 2 0=8 ∧
    g.val=1 ∧ (row80 w a b c d e f g).getD 2 0=6)

theorem early_image (w : Fin 19) (a : Fin 2)
    (hw : w.val∈[4,9]) (ha : a.val=0) :
    row74 w a=[4,6,3,9] := by
  have ae : a=(0 : Fin 2) := Fin.ext ha
  subst a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h4 | h9
  · have we : w=(4 : Fin 19) := Fin.ext h4
    subst w
    rfl
  · have we : w=(9 : Fin 19) := Fin.ext h9
    subst w
    rfl

private theorem checked3 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) a b c d e f g →
      Safe (3 : Fin 19) a b c d e f g →
        Refined (3 : Fin 19) a b c d e f g := by
  unfold Gate Safe Refined
  decide +kernel

private theorem checked4 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) a b c d e f g →
      Safe (4 : Fin 19) a b c d e f g →
        Refined (4 : Fin 19) a b c d e f g := by
  unfold Gate Safe Refined
  decide +kernel

private theorem checked8 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) a b c d e f g →
      Safe (8 : Fin 19) a b c d e f g →
        Refined (8 : Fin 19) a b c d e f g := by
  unfold Gate Safe Refined
  decide +kernel

private theorem checked9 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) a b c d e f g →
      Safe (9 : Fin 19) a b c d e f g →
        Refined (9 : Fin 19) a b c d e f g := by
  unfold Gate Safe Refined
  decide +kernel

theorem safe_refinement (w : Fin 19) (a b c d e f g : Fin 2)
    (lower : 2≤w.val) (upper : w.val≤13)
    (gate : Gate w a b c d e f g) (safe : Safe w a b c d e f g) :
    Refined w a b c d e f g := by
  have values := (gate_selected w a b c d e f g lower upper gate).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  rcases values with h3 | h4 | h8 | h9
  · have we : w=(3 : Fin 19) := Fin.ext h3
    subst w
    exact checked3 a b c d e f g gate safe
  · have we : w=(4 : Fin 19) := Fin.ext h4
    subst w
    exact checked4 a b c d e f g gate safe
  · have we : w=(8 : Fin 19) := Fin.ext h8
    subst w
    exact checked8 a b c d e f g gate safe
  · have we : w=(9 : Fin 19) := Fin.ext h9
    subst w
    exact checked9 a b c d e f g gate safe

#print axioms early_image
#print axioms safe_refinement
end W20ScalarT240.Terminal73ElevenShiftedRefined
