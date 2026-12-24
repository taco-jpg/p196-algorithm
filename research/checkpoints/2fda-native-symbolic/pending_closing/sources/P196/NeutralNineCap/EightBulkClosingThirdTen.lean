import Lean.PrivateName
import P196.NeutralNineCap.EightBulkClosingPair
import P196.NeutralNineCap.EightBulkOpeningThirdTen

/-! The true final pair intersects the transported opening alphabet in
three fourth coefficients before [10,1,4]. All middle coefficients and
prefix carries come from the same original returned family. -/
namespace NeutralNineCap.EightBulkClosingThirdTen
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "thirdTenTerminalTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPairArithmetic
    `NeutralNineCap.EightBulkClosingPairArithmetic.terminal_two_options))
macro "thirdTenClosingWindows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.actual_closing_windows))
macro "thirdTenActualSuffixPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkClosingPair
    `NeutralNineCap.EightBulkClosingPair.actual_suffix_pair))

private theorem even_fifteen_zero_predecessor_ge
    (a b c d l A : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,15,0,2]) : 5≤A := by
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
     (d+r)/10+(d+1)%10]=[A,15,0,2] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨hA,hB,hC,hD⟩ := he
  have hd10 : d=10 := by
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
  have hc9 : c=9 := by omega
  have hq0 : q=0 := by
    have he : (c+q)/10=0 := hr0
    omega
  have hB' : 9+(b+1)%10=15 := by
    simpa only [hc9,hq0,hhigh,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hB
  have hb9 : b≤9 := by
    have he : (b+p)/10=0 := hq0
    omega
  have hb5 : b=5 := by omega
  have hpm : (5+p)%10=5+p := Nat.mod_eq_of_lt (by omega)
  have hA' : 5+p+a%10=A := by
    simpa only [hb5,hc9,hhigh,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hpm] using hA
  omega

private theorem odd_ten_one_inverse
    (A B C m x : Nat) (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (ho : oddTail [A,B,C] m 2=[x,10,1,4]) :
    B=15 ∧ C=0 ∧ A+m<10 ∧ x=(A+m)%10+(A+1)%10 := by
  let p := (A+m)/10
  let q := (B+p)/10
  let r := (C+q)/10
  have hp : p≤1 := by dsimp only [p]; omega
  have hq : q≤1 := by dsimp only [q]; omega
  rw [odd_three_formula] at ho
  change
    [(A+m)%10+(A+(B+C/10)/10)%10,
     (B+p)%10+(B+C/10)%10,
     (C+q)%10+C%10,4+r]=[x,10,1,4] at ho
  simp only [List.cons.injEq,and_true] at ho
  obtain ⟨hx,hy,hz,hborder⟩ := ho
  have hr0 : r=0 := by omega
  have hCq : C+q<10 := by
    have he : (C+q)/10=0 := hr0
    omega
  have hCm : C%10=C := Nat.mod_eq_of_lt (by omega)
  have hCqm : (C+q)%10=C+q := Nat.mod_eq_of_lt hCq
  have hC0 : C=0 := by omega
  have hq1 : q=1 := by omega
  have hy' : (B+p)%10+B%10=10 := by
    simpa only [hC0,Nat.zero_div,Nat.add_zero] using hy
  have hB10 : 10≤B := by
    by_cases hsmall : 10≤B
    · exact hsmall
    · have hB9 : B=9 := by
        have he : (B+p)/10=1 := hq1
        omega
      have hp1 : p=1 := by
        have he : (B+p)/10=1 := hq1
        omega
      omega
  have hBm : B%10=B-10 := by omega
  have hBpm : (B+p)%10=B+p-10 := by omega
  have hB15 : B=15 := by omega
  have hp0 : p=0 := by omega
  have hAm : A+m<10 := by
    have he : (A+m)/10=0 := hp0
    omega
  refine ⟨hB15,hC0,hAm,?_⟩
  simpa only [hB15,hC0,Nat.zero_div,Nat.add_zero,Nat.reduceDiv] using hx.symm

/-- The same middle row connects the two genuine final suffix maps. -/
theorem closing_third_ten_fourth_ge_nine
    (a b c d l A B C m x : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[x,10,1,4]) : 9≤x := by
  obtain ⟨hB15,hC0,hAm,hx⟩ := odd_ten_one_inverse A B C m x hA hB hC hm ho
  have hA5 := even_fifteen_zero_predecessor_ge a b c d l A ha hb hc hd hl
    (by simpa only [hB15,hC0] using he)
  by_cases h9 : A=9
  · have hm0 : m=0 := by omega
    simp only [h9,hm0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hx
    omega
  · have hmod : (A+m)%10=A+m := Nat.mod_eq_of_lt hAm
    have hmod1 : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem returning_full_fourth_ge_nine
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (x : Nat) (hroot : word 0++R 0=P0++[x,10,1,4]) : 9≤x := by
  obtain ⟨hXb,hYb,hlen,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    thirdTenActualSuffixPair X Y (word 0++R 0) P0 1 0 (highA 302) 9 x 10 1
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
  exact closing_third_ten_fourth_ge_nine a b c d (exitCarry P 1)
    A B C (exitCarry W 0) x ha hb hc hd hP hA hB hC hW heT hoT

/-- Intersect the original closing pair with the imported seven-window
transport, without changing the original period or any intermediate row. -/
theorem returning_full_third_ten_fourth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : word 0++R 0=P++[x,10,1,4]) :
    x=9 ∨ x=13 ∨ x=14 := by
  have hlo := returning_full_fourth_ge_nine k R hk h P x hroot
  have hop := EightBulkOpeningThirdTen.returning_full_third_ten_fourth_options
    k R hk h P x hroot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hop
  omega

theorem returning_cap_third_ten_fourth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (x : Nat) (hroot : R 0=P++[x,10,1,4]) :
    x=9 ∨ x=13 ∨ x=14 := by
  apply returning_full_third_ten_fourth_options k R hk h (word 0++P) x
  simp only [hroot,List.append_assoc]

#print axioms closing_third_ten_fourth_ge_nine
#print axioms returning_full_third_ten_fourth_options
#print axioms returning_cap_third_ten_fourth_options
end NeutralNineCap.EightBulkClosingThirdTen
