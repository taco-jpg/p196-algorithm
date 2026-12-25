import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFourteenOneOpening

/-! Identify the actual final two suffixes of the surviving original
[15,14,1,4] branch. The border2 belongs to the even-window equation;
it is not an extra coefficient in the actual phase303 row.
This source is strict pending and does not exclude the whole branch. -/
namespace NeutralNineCap.EightBulkFourteenOneClosingProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkClosingPairArithmetic

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFourteenClosingInlet" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneArithmetic
    `NeutralNineCap.EightBulkFourteenOneArithmetic.inlet_binary))
macro "existingFourteenClosingLastZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneArithmetic
    `NeutralNineCap.EightBulkFourteenOneArithmetic.last_two_zero))
macro "existingFourteenClosingNineReset" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneArithmetic
    `NeutralNineCap.EightBulkFourteenOneArithmetic.nine_reset))
macro "existingFourteenClosingSeven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneArithmetic
    `NeutralNineCap.EightBulkFourteenOneArithmetic.source_seven))
macro "existingFourteenClosingSevenMod" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneArithmetic
    `NeutralNineCap.EightBulkFourteenOneArithmetic.seven_mod))
macro "existingFourteenClosingLower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneArithmetic
    `NeutralNineCap.EightBulkFourteenOneArithmetic.even_seventeen_zero_predecessor_ge))
macro "existingFourteenClosingOddInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourteenOneArithmetic
    `NeutralNineCap.EightBulkFourteenOneArithmetic.odd_fourteen_one_inverse))

private theorem select_seven (A m : Nat)
    (hA : 7≤A) (hAm : A+m<10)
    (hx : 15=(A+m)%10+(A+1)%10) : A=7 ∧ m=0 := by
  by_cases hA9 : A=9
  · have hm0 : m=0 := by omega
    have hh : 15=9 := by
      simpa only [hA9,hm0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hx
    omega
  · have hmod : (A+m)%10=A+m := Nat.mod_eq_of_lt hAm
    have hmod1 : (A+1)%10=A+1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod,hmod1] at hx
    omega

private theorem head_zero (a l : Nat)
    (h : 7+(a+l)/10+a%10=7) : a=0 := by
  have hq : (a+l)/10=0 := by omega
  have ha : a<10 := by omega
  have hm : a%10=a := Nat.mod_eq_of_lt ha
  rw [hm] at h
  omega

private theorem even_seven_full_inverse
    (a b c d l : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (he : evenTail [a,b,c,d] l 1 0=[7,17,0,2]) :
    a=0 ∧ b=7 ∧ c=9 ∧ d=10 := by
  let p := (a+l)/10
  let q := (b+p)/10
  let r := (c+q)/10
  have hp : p≤1 := existingFourteenClosingInlet a l ha hl
  have hq : q≤1 := existingFourteenClosingInlet b p hb hp
  have hr : r≤1 := existingFourteenClosingInlet c q hc hq
  rw [even_four_formula] at he
  change
    [(b+p)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
     (c+q)%10+(b+(c+(d+1)/10)/10)%10,
     (d+r)%10+(c+(d+1)/10)%10,
     (d+r)/10+(d+1)%10]=[7,17,0,2] at he
  simp only [List.cons.injEq,and_true] at he
  obtain ⟨hA,hB,hC,hD⟩ := he
  obtain ⟨hd10,hr0,hc9⟩ := existingFourteenClosingLastZero c d r hc hd hr hC hD
  have hhigh : (d+1)/10=1 := by
    simp only [hd10,Nat.reduceAdd,Nat.reduceDiv]
  have hr' : (c+q)/10=0 := hr0
  have hq0 : q=0 := existingFourteenClosingNineReset q hq (by simpa only [hc9] using hr')
  have hB' : 9+(b+1)%10=17 := by
    simpa only [hc9,hq0,hhigh,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hB
  have hb7 : b=7 := existingFourteenClosingSeven b p hb hp hq0 hB'
  have hpm : (7+p)%10=7+p := existingFourteenClosingSevenMod p hp
  have hA' : 7+p+a%10=7 := by
    simpa only [hb7,hc9,hhigh,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,hpm] using hA
  exact ⟨head_zero a l hA',hb7,hc9,hd10⟩


/-- Both final tail equations use one actual middle row. -/
theorem closing_fifteen_scalar_profile
    (a b c d l A B C m : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[15,14,1,4]) :
    a=0 ∧ b=7 ∧ c=9 ∧ d=10 ∧ A=7 ∧ B=17 ∧ C=0 ∧ m=0 := by
  obtain ⟨hB17,hC0,hAm,hx⟩ :=
    existingFourteenClosingOddInverse A B C m 15 hA hB hC hm ho
  have hAlo := existingFourteenClosingLower a b c d l A ha hb hc hd hl
    (by simpa only [hB17,hC0] using he)
  obtain ⟨hA7,hm0⟩ := select_seven A m hAlo hAm hx
  obtain ⟨ha0,hb7,hc9,hd10⟩ := even_seven_full_inverse a b c d l ha hb hc hd hl
    (by simpa only [hA7,hB17,hC0] using he)
  exact ⟨ha0,hb7,hc9,hd10,hA7,hB17,hC0,hm0⟩

/-- The original root selection forces the actual final pair.
The even prefix carry remains its actual value; the odd prefix exit is0. -/
theorem returning_full_fourteen_one_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (x : Nat) (hroot : word 0++R 0=P0++[x,14,1,4]) :
    x=15 ∧ ∃ P W : List Nat,
      word (304*k-2)++R (304*k-2)=P++[0,7,9,10] ∧
      word (304*k-1)++R (304*k-1)=W++[7,17,0] ∧ exitCarry W 0=0 := by
  have hx15 := EightBulkFourteenOneOpening.returning_full_fourteen_one_fourth_eq_fifteen
    k R hk h P0 x hroot
  have hroot15 : word 0++R 0=P0++[15,14,1,4] := by
    simpa only [hx15] using hroot
  obtain ⟨hXb,hYb,hlen,he,ho⟩ := thirdTenClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  obtain ⟨P,W,a,b,c,d,A,B,C,hX,hY,heT,hoT⟩ :=
    thirdTenActualSuffixPair X Y (word 0++R 0) P0 1 0 (highA 302) 9 15 14 1
      hlen he ho hroot15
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
  obtain ⟨ha0,hb7,hc9,hd10,hA7,hB17,hC0,hm0⟩ :=
    closing_fifteen_scalar_profile a b c d (exitCarry P 1) A B C (exitCarry W 0)
      ha hb hc hd hP hA hB hC hW heT hoT
  refine ⟨hx15,P,W,?_,?_,hm0⟩
  · simpa only [ha0,hb7,hc9,hd10] using hX
  · simpa only [hA7,hB17,hC0] using hY

theorem returning_cap_fourteen_one_closing_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (x : Nat) (hroot : R 0=P0++[x,14,1,4]) :
    x=15 ∧ ∃ P W : List Nat,
      word (304*k-2)++R (304*k-2)=P++[0,7,9,10] ∧
      word (304*k-1)++R (304*k-1)=W++[7,17,0] ∧ exitCarry W 0=0 := by
  apply returning_full_fourteen_one_closing_profile k R hk h (word 0++P0) x
  simp only [hroot,List.append_assoc]

#print axioms closing_fifteen_scalar_profile
#print axioms returning_full_fourteen_one_closing_profile
#print axioms returning_cap_fourteen_one_closing_profile
end NeutralNineCap.EightBulkFourteenOneClosingProfile
