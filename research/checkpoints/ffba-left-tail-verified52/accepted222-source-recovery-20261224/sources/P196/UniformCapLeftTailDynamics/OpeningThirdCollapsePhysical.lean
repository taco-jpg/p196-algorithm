import P196.UniformCapLeftTailDynamics.RootFifteenOpening
import P196.UniformCapLeftTailDynamics.ClosingOpeningCompatibility

/-! The original actual-root662 conclusion with its unchanged public
statement. After the original3653 compiler reached its actual1200-second
limit, phase2/3 arithmetic is supplied by the reviewed shared helpers.
The generic q5/6 conclusion is used with the existing actual lower bound6.
The failed source and receipt remain preserved; this repair is uncompiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open OpeningThirdInternal

theorem returning_left_opening_third_six (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P0 R : List Nat) (q : Nat)
    (hs0 : Q 0=P0++[6,6,2]) (hs1 : Q 1=R++[q,12,8]) :
    q=6 := by
  obtain ⟨P,T,w,v,_,hroot,_,hrel⟩ :=
    returning_left_closing_opening_compatibility Q h P0 R q hs0 hs1
  rcases hrel with ⟨_,_,_,_,_,_,_,_,_,hq6,hq16,_⟩
  have hwidth : 4≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hq := returning_phase1_third_five_or_six Q h hwidth R q hs1
    (Nat.le_trans (by decide : 5≤6) hq6) hq16
  rcases hq with hfive|hsix
  · omega
  · exact hsix

#print axioms returning_left_opening_third_six
end UniformCapLeftTailDynamics
