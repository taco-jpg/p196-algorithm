import P196.NeutralNineRightWidthSix.Data
import P196.NeutralNineRightWidthFour.Exclusion
import Lean.PrivateName

namespace NeutralNineRightWidthSix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open NeutralNineCap Agent2Exterior PaperMod11
open NeutralNineRightFiniteSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

macro "existingNeutralRightFourShapeForSix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineRightWidthFour.Exclusion
    `NeutralNineRightWidthFour.four_shape))

private theorem six_shape (P : List Nat) (hw : P.length=6) :
    ∃ a b c d e f : Nat, P=[a,b,c,d,e,f] := by
  cases P with
  | nil => simp at hw
  | cons a P =>
    cases P with
    | nil => simp at hw
    | cons b P =>
      have ht : P.length=4 := by
        simp only [List.length_cons] at hw
        omega
      obtain ⟨c,d,e,f,h⟩ := existingNeutralRightFourShapeForSix P ht
      exact ⟨a,b,c,d,e,f,congrArg (List.cons a) (congrArg (List.cons b) h)⟩

theorem actual_root_mem (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hw : (Q 0).length=6)
    (hR : ReturningNeutralRightCap C Q) : Q 0∈roots := by
  have hpos : 0<(Q 0).length := by omega
  rcases six_shape (Q 0) hw with ⟨a,b,c,d,x,z,hroot⟩
  have hz := (returning_neutral_root_terminal_four C Q hR [a,b,c,d,x] z
    (by simpa using hroot)).1
  subst z
  have hx := returning_neutral_root_penultimate_options C Q hR [a,b,c,d] x 4
    (by simpa using hroot)
  have ha : a<19 := by
    have h := (hR 0 (by decide)).2.1 a (by simp [hroot])
    omega
  have hb : b<19 := by
    have h := (hR 0 (by decide)).2.1 b (by simp [hroot])
    omega
  have hc : c<19 := by
    have h := (hR 0 (by decide)).2.1 c (by simp [hroot])
    omega
  have hd : d<19 := by
    have h := (hR 0 (by decide)).2.1 d (by simp [hroot])
    omega
  have hs := returning_neutral_root_four_defects C Q hW hpos hR
  have hr := returning_neutral_root_charge C Q hW hpos hR
  rw [hroot] at hs hr
  have hcharge : alternatingSum [a,b,c,d,x,4]%11=8 := by simpa using hr
  have hten : x=10 → d∈[1,3,5,10,12,14] := by
    intro he
    subst x
    exact returning_neutral_root_ten_options C Q hR [a,b,c] d
      (by simpa using hroot)
  have hkeep : rootAllowed [a,b,c,d,x,4]=true := by
    unfold rootAllowed
    apply decide_eq_true
    change 4≤([a,b,c,d,x,4].filter (fun v => decide (v≠9))).length ∧
      alternatingSum [a,b,c,d,x,4]%11=8 ∧ (x=10 → d∈[1,3,5,10,12,14])
    exact ⟨hs,hcharge,hten⟩
  have hm := generated_mem a b c d x ha hb hc hd hx hkeep
  rw [← roots_generated] at hm
  simpa only [hroot] using hm

#print axioms actual_root_mem
end NeutralNineRightWidthSix
