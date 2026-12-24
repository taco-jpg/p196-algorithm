import P196.UniformCapLeftTailDynamics.OpeningThirdPhaseOne
import P196.UniformCapLeftTailDynamics.OpeningThirdPhaseTwo
import P196.UniformCapLeftTailDynamics.OpeningThirdPhaseThree
import P196.UniformCapLeftTailDynamics.OpeningThirdPhaseFour
import P196.UniformCapLeftTailDynamics.OpeningThirdCollapse

/-! The actual phase1-to4 reduction with lower bound five.
The q=5 branch is retained. The checked scalar theorem is used only
when q>=6; the phase2/3 arithmetic is isolated in reusable small modules.
No root662 premise or modified returning-cap assumption is introduced. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A true phase-one third coefficient at least five can only be five
or six. All intermediate rows and normalization exits remain actual. -/
theorem returning_phase1_third_five_or_six (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hwidth : 4≤(Q 0).length)
    (R : List Nat) (q : Nat) (hs1 : Q 1=R++[q,12,8])
    (hq5 : 5≤q) (hq16 : q≤16) : q=5 ∨ q=6 := by
  by_cases he : q=5
  · exact Or.inl he
  have hq6 : 6≤q := by omega
  right
  let k1 := exitCarry R (tableFrame 1).lowIn
  let k2 := exitCarry (prefix3 (Q 2)) (tableFrame 2).lowIn
  let a := (q+k1)/10
  let w2 := tail2 (Q 2)
  let z3 := tail1 (Q 3)
  let a3 := (tail2 (Q 3)+exitCarry (prefix3 (Q 3)) (tableFrame 3).lowIn)/10
  let b3 := (z3+a3)/10
  let x4 := tail0 (Q 4)
  have htriple := returning_phase1_triple Q h hwidth R q hs1
  change w2=(q+k1)%10+(q+1)%10 ∧
    tail1 (Q 2)=4+a ∧ tail0 (Q 2)=17 at htriple
  obtain ⟨hw2,hz2,hx2⟩ := htriple
  have hp1 := returning_left_two_tail 0 Q h (by omega) 1 (by decide)
  change TwoTailStep false false 4
    (tail1 (Q 1)) (tail0 (Q 1)) (tail2 (Q 1))
    (exitCarry (prefix3 (Q 1)) (tableFrame 1).lowIn)
    (tail1 (Q 2)) (tail0 (Q 2)) at hp1
  have ht1 := opening_append_tails R q 12 8
  rw [hs1,ht1.1,ht1.2.1,ht1.2.2.1,ht1.2.2.2] at hp1
  change TwoTailStep false false 4 12 8 q k1
    (tail1 (Q 2)) (tail0 (Q 2)) at hp1
  dsimp only [TwoTailStep] at hp1
  rcases hp1 with ⟨_,_,_,_,hk1,_,_,_,_,_⟩
  have ha : a≤1 := by dsimp only [a]; omega
  have hp2 := returning_phase2_pair_formula Q h (by omega) a ha hz2 hx2
  change k2≤1 ∧ tail0 (Q 3)=12+a ∧
    z3=4+a+(w2+k2)/10+w2%10 at hp2
  obtain ⟨hk2,hx3,hz3⟩ := hp2
  have hp3 := returning_phase3_last_formula Q h (by omega) a ha hx3
  change a3≤1 ∧ x4=5+2*a+b3 at hp3
  obtain ⟨ha3,hx4⟩ := hp3
  have hres : x4%9=5 := opening_phase4_residue Q h (by omega)
  exact opening_third_residue_forces_six q k1 k2 a3 a w2 z3 b3 x4
    hq6 hq16 hk1 hk2 ha3 rfl hw2 hz3 rfl hx4 hres

#print axioms returning_phase1_third_five_or_six
end UniformCapLeftTailDynamics
