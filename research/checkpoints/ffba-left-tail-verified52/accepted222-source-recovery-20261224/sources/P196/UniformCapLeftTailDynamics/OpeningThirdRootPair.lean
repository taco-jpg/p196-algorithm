import P196.UniformCapLeftTailDynamics.OpeningThirdLists

/-! The actual root suffix [6,6,2] determines the next true last pair.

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

open OpeningThirdInternal

theorem returning_root662_next_pair (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P0 : List Nat)
    (hs0 : Q 0=P0++[6,6,2]) :
    tail1 (Q 1)=12 ∧ tail0 (Q 1)=8 := by
  have hwidth : 3≤(Q 0).length := by
    rw [hs0]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hp := returning_left_two_tail 0 Q h hwidth 0 (by decide)
  change TwoTailStep true false 2
    (tail1 (Q 0)) (tail0 (Q 0)) (tail2 (Q 0))
    (exitCarry (prefix3 (Q 0)) (tableFrame 0).lowIn)
    (tail1 (Q 1)) (tail0 (Q 1)) at hp
  have ht := opening_append_tails P0 6 6 2
  rw [hs0,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2] at hp
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,_,hk,_,_,_,hx,hz⟩
  have hx' := hx rfl
  have ha : (6+exitCarry P0 (tableFrame 0).lowIn)/10=0 := by omega
  rw [ha] at hx' hz
  change tail0 (Q 1)=8 at hx'
  change tail1 (Q 1)=12 at hz
  exact ⟨hz,hx'⟩

#print axioms returning_root662_next_pair
end UniformCapLeftTailDynamics
