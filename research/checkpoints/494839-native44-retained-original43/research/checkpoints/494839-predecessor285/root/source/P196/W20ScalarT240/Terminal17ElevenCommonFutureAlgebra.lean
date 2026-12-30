import P196.W20ScalarT240.Terminal17FifteenOuterAlgebra

namespace W20ScalarT240.Terminal17ElevenCommonFuture
open ExceptionalPrefix Terminal76Boundary Terminal17HighSixth
open Terminal17FifteenFuture Terminal17FifteenOuter
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem eight_rows : ∀ b c d : Fin 2,
    row18 1 8 1=[1,15,17,3,3,18] ∧
    row19 1 8 1 b=[6,7,14,11,6,12] ∧
    row20 1 8 1 b c=[12,15,9,3,14,4+c.val] ∧
    row21 1 8 1 b c d=[9,5,13,8,9+c.val] := by
  decide +kernel

theorem small_tail_selection (c t e f g h : Nat) (hc : c≤1)
    (ht : t=9+c) (p : TailSelected 2 t e f g h) :
    g=0 ∧ h=1 ∧
      ((c=0 ∧ t=9 ∧ e=1 ∧ f=1) ∨ (c=1 ∧ t=10 ∧ e=0)) := by
  have output := two_selection_output t e f g h p
  have choice : TwoCases 18 1 c t e := by
    unfold TwoCases TwoOutput at *
    omega
  have last := two_selection_last 18 1 c t e f g h p choice
  refine ⟨last.1,last.2.1,?_⟩
  rcases choice.2.2 with s | s
  · exact Or.inl ⟨s.1,s.2.1,s.2.2,last.2.2.1 s.1⟩
  · exact Or.inr s

#print axioms eight_rows
#print axioms small_tail_selection
end W20ScalarT240.Terminal17ElevenCommonFuture
