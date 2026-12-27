import P196.UniformCapGluing.RightPhaseSeventyOneFourthOneTripleOneOne75
import P196.UniformCapGluing.RightPhaseSeventySixPrefix147161LateCarries

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Thin continuation of the retained original71 fourth-one triple-one branch.
The previous zero73 and zero75 exclusions remain unchanged. Their actual
row76 prefix feeds the separate original76--84 late-carry refinement.
No repeated mathematical credit and no native acceptance are claimed.
-/
namespace N76RightPhaseSeventyOneFourthOneTripleOneLateCarries
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem right228_phase71_fourth_one_triple_one_late_carries
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a71 : coeff (R 71) 0=10) (b71 : coeff (R 71) 1=12)
    (c71 : coeff (R 71) 2=17) (d71 : coeff (R 71) 3=1)
    (oneE71 : exitCarry ((R 71).drop 4).reverse (tableFrame 71).highIn=1)
    (oneE73 : exitCarry ((R 73).drop 4).reverse (tableFrame 73).highIn=1)
    (oneE75 : exitCarry ((R 75).drop 4).reverse (tableFrame 75).highIn=1) :
    let D := fun t : Nat => coeff (R t) 3
    let K := fun t : Nat =>
      exitCarry ((R t).drop 3).reverse (tableFrame (t%76)).highIn
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
    exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=1 ∧
      exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=1 ∧
      E 77=1 ∧ E 79=1 ∧ D 77=8 ∧ D 78=18 ∧ D 79=8 ∧
      D 80=18 ∧ D 81=12 ∧ K 81=1 ∧
      D 82=5+E 81 ∧ K 82=0 ∧ D 83=9+E 81 ∧ K 83=1 ∧
      1≤E 81+E 83 ∧ coeff (R 84) 0=2 ∧ coeff (R 84) 1=0 ∧
      ((E 81=0 ∧ E 83=1 ∧ coeff (R 84) 2=0) ∨
       (E 81=1 ∧ coeff (R 84) 2=1+E 83)) := by
  have prior :=
    N76RightPhaseSeventyOneFourthOneTripleOneOne75.right228_phase71_fourth_one_triple_one_drop5_seventyfive_one
      R h hw a71 b71 c71 d71 oneE71 oneE73 oneE75
  rcases prior with ⟨one73,one75,_f74,_f75,a76,b76,c76,d76⟩
  exact ⟨one73,one75,
    N76RightPhaseSeventySixPrefix147161LateCarries.right228_phase76_prefix147161_late_carries
      R h hw a76 b76 c76 d76⟩

#print axioms right228_phase71_fourth_one_triple_one_late_carries
end N76RightPhaseSeventyOneFourthOneTripleOneLateCarries
