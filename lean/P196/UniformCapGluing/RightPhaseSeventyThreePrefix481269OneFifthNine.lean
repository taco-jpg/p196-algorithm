import P196.UniformCapGluing.RightPhaseSeventyThreePrefix481269OneFifthPullback
import P196.UniformCapGluing.RightPhaseSeventySixPrefix145911Fifth77HighCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The actual73 one-fifth branch retains exactly the two fifth77=9 cases.
The existing actual73 pullback supplies the independent width6 and
same-row coefficients/exits; the new original76 obstruction removes
the two fifth77=10 cases. No new physical premise or free port is used.
All imported mathematics receives zero repeated credit.
This is separate from the fixed34 selection.
-/
namespace N76RightPhaseSeventyThreePrefix481269OneFifthNine
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem right228_phase73_prefix481269_one_fifth_nine
    (R : Nat → List Nat) (h : Right228 R 0)
    (a73 : coeff (R 73) 0=4) (b73 : coeff (R 73) 1=8)
    (c73 : coeff (R 73) 2=12) (d73 : coeff (R 73) 3=6)
    (f73 : coeff (R 73) 4=9)
    (oneG73 : exitCarry ((R 73).drop 5).reverse (tableFrame 73).highIn=1)
    (oneG74 : exitCarry ((R 74).drop 5).reverse (tableFrame 74).highIn=1)
    (zeroG75 : exitCarry ((R 75).drop 5).reverse (tableFrame 75).highIn=0) :
  let F := fun t : Nat => coeff (R t) 4
  let X := fun t : Nat => coeff (R t) 5
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  let I := fun t : Nat =>
    exitCarry ((R t).drop 6).reverse (tableFrame (t%76)).highIn
  (∀ p : Fin 228,6≤(R p).length) ∧
    coeff (R 76) 0=14 ∧ coeff (R 76) 1=5 ∧ coeff (R 76) 2=9 ∧
    coeff (R 76) 3=11 ∧ E 77=1 ∧ F 77=9 ∧ G 77=1 ∧
    ((X 73=16 ∧ I 73=0 ∧ X 74=12 ∧ X 75=3 ∧ I 75=1 ∧
        F 76=7 ∧ E 76=0) ∨
     (X 73=18 ∧ I 73=1 ∧ X 74=17 ∧ X 75=8 ∧ I 75=0 ∧
        F 76=16 ∧ E 76=1)) := by
  obtain ⟨hw6,a76,b76,c76,d76,e77,cases⟩ :=
    N76RightPhaseSeventyThreePrefix481269OneFifthPullback.right228_phase73_prefix481269_one_fifth_pullback
      R h a73 b73 c73 d73 f73 oneG73 oneG74 zeroG75
  rcases cases with first|second|third|fourth
  · obtain ⟨x73,i73,x74,x75,i75,f76,e76,f77,g77⟩ := first
    exact ⟨hw6,a76,b76,c76,d76,e77,f77,g77,
      Or.inl ⟨x73,i73,x74,x75,i75,f76,e76⟩⟩
  · obtain ⟨_,_,_,_,_,_,_,f77⟩ := second
    exact False.elim
      (N76RightPhaseSeventySixPrefix145911Fifth77HighCut.right228_phase76_prefix145911_fifth77_high_impossible
        R h a76 b76 c76 d76 (Or.inl f77))
  · obtain ⟨x73,i73,x74,x75,i75,f76,e76,f77,g77⟩ := third
    exact ⟨hw6,a76,b76,c76,d76,e77,f77,g77,
      Or.inr ⟨x73,i73,x74,x75,i75,f76,e76⟩⟩
  · obtain ⟨_,_,_,_,_,_,_,f77⟩ := fourth
    exact False.elim
      (N76RightPhaseSeventySixPrefix145911Fifth77HighCut.right228_phase76_prefix145911_fifth77_high_impossible
        R h a76 b76 c76 d76 (Or.inl f77))

#print axioms right228_phase73_prefix481269_one_fifth_nine
end N76RightPhaseSeventyThreePrefix481269OneFifthNine
