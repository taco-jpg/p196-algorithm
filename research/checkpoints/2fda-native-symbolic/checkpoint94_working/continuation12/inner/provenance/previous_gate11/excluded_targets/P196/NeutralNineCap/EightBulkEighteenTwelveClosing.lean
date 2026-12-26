import Lean.PrivateName
import P196.NeutralNineCap.EightBulkSixteenTwelveClosing

/-! Actual final two rows for the original [18,12,1,4] branch. -/
namespace NeutralNineCap.EightBulkEighteenTwelveClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkClosingPairArithmetic
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingEighteenTwelveClosingOddInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveOneClosingArithmetic
    `NeutralNineCap.EightBulkTwelveOneClosingArithmetic.odd_twelve_one_inverse))

macro "existingEighteenTwelveEvenProfile" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixteenTwelveClosing
    `NeutralNineCap.EightBulkSixteenTwelveClosing.even_sixteen_zero_predecessor_profile))

private theorem middle_eighteen (A m : Nat) (hm : m≤1)
    (hAm : A+m<10) (he : 18=(A+m)%10+(A+1)%10) : A=8 ∧ m=1 := by omega

private theorem first_eighteen (a l : Nat) (ha : a≤18) (hl : l≤1)
    (he : 8=6+(a+l)/10+a%10) : a=2 ∨ a=11 := by
  by_cases hsmall : a<10
  · have hr : a%10=a := Nat.mod_eq_of_lt hsmall
    have ha2 : a≤2 := by omega
    have hq : (a+l)/10=0 := Nat.div_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · have hq : (a+l)/10=1 := by omega
    have hr : a%10=a-10 := by omega
    exact Or.inr (by omega)

private theorem closing_eighteen_profile
    (a b c d l A B C m : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[18,12,1,4]) :
    (a=2 ∨ a=11) ∧ b=6 ∧ c=9 ∧ d=10 ∧ A=8 ∧ B=16 ∧ C=0 ∧ m=1 := by
  obtain ⟨hB16,hC0,hAm,h18⟩ := existingEighteenTwelveClosingOddInverse
    A B C m 18 hA hB hC hm ho
  obtain ⟨hb6,hc9,hd10,hAe⟩ := existingEighteenTwelveEvenProfile
    a b c d l A ha hb hc hd hl (by simpa only [hB16,hC0] using he)
  obtain ⟨hA8,hm1⟩ := middle_eighteen A m hm hAm h18
  have haopt := first_eighteen a l ha hl (by simpa only [hA8] using hAe)
  exact ⟨haopt,hb6,hc9,hd10,hA8,hB16,hC0,hm1⟩

theorem returning_full_eighteen_twelve_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[18,12,1,4]) :
    ∃ P W a,
      word (304*k-2)++R (304*k-2)=P++[a,6,9,10] ∧
      word (304*k-1)++R (304*k-1)=W++[8,16,0] ∧
      (a=2 ∨ a=11) ∧ exitCarry W 0=1 := by
  obtain ⟨hXb,hYb,hlen,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    thirdTenActualSuffixPair X Y (word 0++R 0) P0 1 0 (highA 302) 9 18 12 1
      hlen he ho hroot
  have ha : a≤18 := hXb a (by change a∈X; rw [hX]; simp)
  have hb : b≤18 := hXb b (by change b∈X; rw [hX]; simp)
  have hc : c≤18 := hXb c (by change c∈X; rw [hX]; simp)
  have hd : d≤18 := hXb d (by change d∈X; rw [hX]; simp)
  have hA : A≤18 := hYb A (by change A∈Y; rw [hY]; simp)
  have hB : B≤18 := hYb B (by change B∈Y; rw [hY]; simp)
  have hC : C≤18 := hYb C (by change C∈Y; rw [hY]; simp)
  have hP : exitCarry P 1≤1 := exit_bound P 1 (by decide) (by
    intro z hz
    apply hXb z
    change z∈X
    rw [hX]
    exact List.mem_append_left _ hz)
  have hW : exitCarry W 0≤1 := exit_bound W 0 (by decide) (by
    intro z hz
    apply hYb z
    change z∈Y
    rw [hY]
    exact List.mem_append_left _ hz)
  obtain ⟨haopt,hb6,hc9,hd10,hA8,hB16,hC0,hm1⟩ :=
    closing_eighteen_profile a b c d (exitCarry P 1) A B C (exitCarry W 0)
      ha hb hc hd hP hA hB hC hW heT hoT
  refine ⟨P,W,a,?_,?_,haopt,hm1⟩
  · simpa only [hb6,hc9,hd10] using hX
  · simpa only [hA8,hB16,hC0] using hY

theorem returning_cap_eighteen_twelve_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[18,12,1,4]) :
    ∃ P W a,
      word (304*k-2)++R (304*k-2)=P++[a,6,9,10] ∧
      word (304*k-1)++R (304*k-1)=W++[8,16,0] ∧
      (a=2 ∨ a=11) ∧ exitCarry W 0=1 := by
  apply returning_full_eighteen_twelve_closing_profile k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_eighteen_twelve_closing_profile
#print axioms returning_cap_eighteen_twelve_closing_profile
end NeutralNineCap.EightBulkEighteenTwelveClosing
