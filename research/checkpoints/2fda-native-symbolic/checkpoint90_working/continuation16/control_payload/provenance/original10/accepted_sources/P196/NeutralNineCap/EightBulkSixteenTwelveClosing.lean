import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTwelveOneClosingArithmetic
import P196.NeutralNineCap.EightBulkClosingThirdTen

/-! Recover the actual final two rows for the original[16,12,1,4] branch. -/
namespace NeutralNineCap.EightBulkSixteenTwelveClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkClosingPairArithmetic
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTwelveClosingOddInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveOneClosingArithmetic
    `NeutralNineCap.EightBulkTwelveOneClosingArithmetic.odd_twelve_one_inverse))

private theorem even_sixteen_zero_predecessor_profile
    (a b c d l A : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,16,0,2]) : b=6 ∧ c=9 ∧ d=10 ∧ A=6+(a+l)/10+a%10 := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  have hr : r≤1 := by dsimp only [r]; omega
  rw [even_four_formula] at he
  change
    [(b+p)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
     (c+q)%10+(b+(c+(d+1)/10)/10)%10,
     (d+r)%10+(c+(d+1)/10)%10,
     (d+r)/10+(d+1)%10]=[A,16,0,2] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨hA,hB,hC,hD⟩ := he
  have hd10 : d=10 := by
    clear hA hB
    rcases thirdTenTerminalTwo d r hd hr hD with h1|h10
    · have hm : (d+r)%10=1+r := by
        rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    · exact h10
  have hlow : (d+r)%10=r := by omega
  have hhigh : (d+1)/10=1 := by omega
  have hcz : r+(c+1)%10=0 := by simpa only [hlow,hhigh] using hC
  have hr0 : r=0 := by omega
  have hc9 : c=9 := by
    clear hA hB hC hD
    omega
  have hq0 : q=0 := by
    clear hA hB hC hD
    have he : (c+q)/10=0 := hr0
    omega
  have hB' : 9+(b+1)%10=16 := by
    simpa only [hc9,hq0,hhigh,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hB
  have hb9 : b≤9 := by
    clear hA hB hC hD
    have he : (b+p)/10=0 := hq0
    omega
  have hb6 : b=6 := by
    clear hA hB hC hD
    omega
  have hpm : (6+p)%10=6+p := Nat.mod_eq_of_lt (by omega)
  have hA' : 6+p+a%10=A := by
    simpa only [hb6,hc9,hhigh,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hpm] using hA
  exact ⟨hb6,hc9,hd10,hA'.symm⟩

private theorem middle_sixteen (A m : Nat) (hm : m≤1)
    (hAm : A+m<10) (he : 16=(A+m)%10+(A+1)%10) : A=7 ∧ m=1 := by omega

private theorem first_sixteen (a l : Nat) (ha : a≤18) (hl : l≤1)
    (he : 7=6+(a+l)/10+a%10) : a=1 ∨ a=10 := by
  by_cases hsmall : a<10
  · have hr : a%10=a := Nat.mod_eq_of_lt hsmall
    have ha1 : a≤1 := by omega
    have hq : (a+l)/10=0 := Nat.div_eq_of_lt (by omega)
    exact Or.inl (by omega)
  · have hq : (a+l)/10=1 := by omega
    have hr : a%10=a-10 := by omega
    exact Or.inr (by omega)

private theorem closing_sixteen_profile
    (a b c d l A B C m : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[16,12,1,4]) :
    (a=1 ∨ a=10) ∧ b=6 ∧ c=9 ∧ d=10 ∧ A=7 ∧ B=16 ∧ C=0 ∧ m=1 := by
  obtain ⟨hB16,hC0,hAm,h16⟩ := existingTwelveClosingOddInverse
    A B C m 16 hA hB hC hm ho
  obtain ⟨hb6,hc9,hd10,hAe⟩ := even_sixteen_zero_predecessor_profile
    a b c d l A ha hb hc hd hl (by simpa only [hB16,hC0] using he)
  obtain ⟨hA7,hm1⟩ := middle_sixteen A m hm hAm h16
  have haopt := first_sixteen a l ha hl (by simpa only [hA7] using hAe)
  exact ⟨haopt,hb6,hc9,hd10,hA7,hB16,hC0,hm1⟩

theorem returning_full_sixteen_twelve_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[16,12,1,4]) :
    ∃ P W a,
      word (304*k-2)++R (304*k-2)=P++[a,6,9,10] ∧
      word (304*k-1)++R (304*k-1)=W++[7,16,0] ∧
      (a=1 ∨ a=10) ∧ exitCarry W 0=1 := by
  obtain ⟨hXb,hYb,hlen,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    thirdTenActualSuffixPair X Y (word 0++R 0) P0 1 0 (highA 302) 9 16 12 1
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
  obtain ⟨haopt,hb6,hc9,hd10,hA7,hB16,hC0,hm1⟩ :=
    closing_sixteen_profile a b c d (exitCarry P 1) A B C (exitCarry W 0)
      ha hb hc hd hP hA hB hC hW heT hoT
  refine ⟨P,W,a,?_,?_,haopt,hm1⟩
  · simpa only [hb6,hc9,hd10] using hX
  · simpa only [hA7,hB16,hC0] using hY

theorem returning_cap_sixteen_twelve_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[16,12,1,4]) :
    ∃ P W a,
      word (304*k-2)++R (304*k-2)=P++[a,6,9,10] ∧
      word (304*k-1)++R (304*k-1)=W++[7,16,0] ∧
      (a=1 ∨ a=10) ∧ exitCarry W 0=1 := by
  apply returning_full_sixteen_twelve_closing_profile k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_sixteen_twelve_closing_profile
#print axioms returning_cap_sixteen_twelve_closing_profile
end NeutralNineCap.EightBulkSixteenTwelveClosing
