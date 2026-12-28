import P196.UniformCapGluing.RightPhaseNinetyTwoPrefix899CarryCut
import P196.UniformCapGluing.RightPhaseNinetyThreePrefix161718FourthCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Actual original92[8,9,9] has fourth coefficient0,5,or9.
The existing necessary-shape theorem supplies independent global width4
and the same-row bound D92+E92<=9. The literal original92 high projection
then gives D93=D92+9, so the new original93 fourth exclusion applies.
No extra width or independent carry premise is introduced.
Four routine support copies receive zero repeated mathematical credit.
-/
namespace N76RightPhaseNinetyTwoPrefix899FourthSelection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

private theorem split_four (V : List Nat) (hv : 4≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::V.drop 4 := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private theorem padded_four_bound
    (u : Nat) (V : List Nat) (hw : 4≤V.length) :
    5<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fourth_shift (d e q : Nat)
    (small : d+e≤9) (value : highPairValue 9 d 0 e=q) :
    q=d+9 := by
  have quotient : (d+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have remainder : d%10=d := Nat.mod_eq_of_lt (by omega)
  simpa only [highPairValue,quotient,remainder,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using value.symm

private theorem fourth_selection (d e q : Nat)
    (small : d+e≤9) (shift : q=d+9)
    (not_bad : ¬((10≤q ∧ q≤13) ∨ (15≤q ∧ q≤17))) :
    d=0 ∨ d=5 ∨ d=9 := by
  omega

theorem right228_phase92_prefix899_fourth_selection
    (R : Nat → List Nat) (h : Right228 R 0)
    (a92 : coeff (R 92) 0=8) (b92 : coeff (R 92) 1=9)
    (c92 : coeff (R 92) 2=9) :
    coeff (R 92) 3=0 ∨ coeff (R 92) 3=5 ∨ coeff (R 92) 3=9 := by
  obtain ⟨hw4,_zero92,small92,a93,b93,c93⟩ :=
    N76RightPhaseNinetyTwoPrefix899CarryCut.right228_phase92_prefix899_necessary_shape
      R h a92 b92 c92
  let E92 : Nat :=
    exitCarry ((R 92).drop 4).reverse (tableFrame 16).highIn
  have small : coeff (R 92) 3+E92≤9 := small92
  have row92 := split_four (R 92) (hw4 (92 : Fin 228))
  rw [a92,b92,c92] at row92
  have edge92 := h 92 (by decide)
  change Accept (rightFrame (tableFrame 16) 0 8 16)
    ([8,8]++R 92) ([16,16]++R 93) at edge92
  rw [row92] at edge92
  have fourth93 := actual_high_value (tableFrame 16) [8,8,8,9]
    ((R 92).drop 4) ([16,16]++R 93) 9 (coeff (R 92) 3) 0 8 16 5
    rfl rfl (padded_four_bound 16 (R 93) (hw4 (93 : Fin 228))) edge92
  change highPairValue 9 (coeff (R 92) 3) 0 E92=coeff (R 93) 3
    at fourth93
  have shift : coeff (R 93) 3=coeff (R 92) 3+9 :=
    fourth_shift (coeff (R 92) 3) E92 (coeff (R 93) 3) small fourth93
  have not_bad :
      ¬((10≤coeff (R 93) 3 ∧ coeff (R 93) 3≤13) ∨
        (15≤coeff (R 93) 3 ∧ coeff (R 93) 3≤17)) := by
    intro bad
    exact N76RightPhaseNinetyThreePrefix161718FourthCut.right228_phase93_prefix161718_fourth_forbidden_impossible
      R h hw4 a93 b93 c93 bad
  exact fourth_selection (coeff (R 92) 3) E92 (coeff (R 93) 3)
    small shift not_bad

end N76RightPhaseNinetyTwoPrefix899FourthSelection

#print axioms N76RightPhaseNinetyTwoPrefix899FourthSelection.right228_phase92_prefix899_fourth_selection
