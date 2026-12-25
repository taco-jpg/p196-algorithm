import P196.NeutralNineRightWidthFive.Certificate
import P196.NeutralNineRightWidthFour.Exclusion
import Lean.PrivateName

namespace NeutralNineRightWidthFive

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open NeutralNineCap Agent2Exterior PaperMod11
open NeutralNineRightFiniteSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

macro "existingNeutralRightFourShape" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineRightWidthFour.Exclusion
    `NeutralNineRightWidthFour.four_shape))

private theorem five_shape (P : List Nat) (hw : P.length=5) :
    ∃ a b c d e : Nat, P=[a,b,c,d,e] := by
  cases P with
  | nil => simp at hw
  | cons a P =>
    have ht : P.length=4 := by
      simp only [List.length_cons] at hw
      omega
    obtain ⟨b,c,d,e,h⟩ := existingNeutralRightFourShape P ht
    exact ⟨a,b,c,d,e,congrArg (List.cons a) h⟩

theorem actual_root_mem (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hw : (Q 0).length=5)
    (hR : ReturningNeutralRightCap C Q) : Q 0∈roots := by
  have hpos : 0<(Q 0).length := by omega
  rcases five_shape (Q 0) hw with ⟨a,b,c,x,d,hroot⟩
  have hd := (returning_neutral_root_terminal_four C Q hR [a,b,c,x] d
    (by simpa using hroot)).1
  subst d
  have hx := returning_neutral_root_penultimate_options C Q hR [a,b,c] x 4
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
  have hs := returning_neutral_root_four_defects C Q hW hpos hR
  have hr := returning_neutral_root_charge C Q hW hpos hR
  rw [hroot] at hs hr
  have hcharge : alternatingSum [a,b,c,x,4]%11=1 := by simpa using hr
  have hten : x=10 → c∈[1,3,5,10,12,14] := by
    intro he
    subst x
    exact returning_neutral_root_ten_options C Q hR [a,b] c
      (by simpa using hroot)
  have hkeep : rootAllowed [a,b,c,x,4]=true := by
    unfold rootAllowed
    apply decide_eq_true
    change 4≤([a,b,c,x,4].filter (fun v => decide (v≠9))).length ∧
      alternatingSum [a,b,c,x,4]%11=1 ∧ (x=10 → c∈[1,3,5,10,12,14])
    exact ⟨hs,hcharge,hten⟩
  have hm := generated_mem a b c x ha hb hc hx hkeep
  rw [← roots_generated] at hm
  simpa only [hroot] using hm

theorem no_right_width_five (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hw : (Q 0).length=5)
    (hR : ReturningNeutralRightCap C Q) : False := by
  have hm := actual_root_mem C Q hW hw hR
  have hf := NeutralNineRightFiniteSearch.actual_follows C Q hW 5 hw
    (by decide) hR 12 0 (by decide)
  have hb : (!(follows 5 12 0 (Q 0)))=true :=
    (List.all_eq_true.mp roots_rejected) (Q 0) hm
  rw [hf] at hb
  cases hb

theorem returning_neutral_width_at_least_six (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q)
    (hpos : 0<(Q 0).length) (hR : ReturningNeutralRightCap C Q) :
    6≤(Q 0).length := by
  have hfive := NeutralNineRightWidthFour.returning_neutral_width_at_least_five
    C Q hW hpos hR
  have hnot : (Q 0).length≠5 := by
    intro hw
    exact no_right_width_five C Q hW hw hR
  omega

#print axioms actual_root_mem
#print axioms no_right_width_five
#print axioms returning_neutral_width_at_least_six
end NeutralNineRightWidthFive
