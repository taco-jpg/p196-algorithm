import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenSmallSixthExclusion
import P196.Actual196NongrowthAdjacency.FiveEighteenElevenSeventeenExclusion
import P196.Actual196FourteenSourceNineReturnSlice03
import P196.Actual196TwoFourteenOuterDescent
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED.
The supplied nongrowing predecessor of actual [10,3,5,9,7,12+n] is retained.
Its two nongrowing source rows are [5,1,12,14,3,6] and [2,10,15,16,11,2].
The latter has a growing predecessor with source
[11,8,7+9*b,9+9*c,2+9*w,9*z]. All original physical cuts remain attached.
The neutral constraints c=0 -> b=w=0, z<=w and carry(9*z)m=z are retained.
No incoming growing alternative of the initial row is discarded.
-/
namespace P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
  (nongrowing_prefix actual_nongrowing_four_relation actual_width_four_positive)
open Actual196FourteenSourceNineReturnSlice
  (growing_prefix_frame growing_actual_interior_balance growing_equal_balance)
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196TwoFourteenOuterDescent (PreviousColumnRow)
open P196.Actual196NongrowthAdjacency.FiveEighteenElevenSeventeenExclusion
  (actual_eleven_seventeen_impossible)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "uHighNgCell[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let owner := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "uHighNgNine[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.C01FinalRowLocal
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

macro "uHighNgSmall[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenSmallSixthExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

macro "uHighNgTail[" n:ident "]" : term => do
  let supplier := `P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes
  let owner := `Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "uHighNgPlusNine[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext
  let owner := `Actual196TwoFourteenOuterOneZero
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

def FirstNongrowingPorts (q : Nat → Nat) (K n : Nat) : Prop :=
  Admissible K q ∧ DecimalDigits.carry q K=0 ∧ n<2 ∧
  wordPrefix (nextColumns q K) 6=[10,3,5,9,7,12+n] ∧
  wordPrefix q 6=[5,1,12,14,3,6] ∧
  wordPrefix (DecimalDigits.carry q) 7=[0,0,0,1,1,0,0] ∧
  wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[0,0,1,1,0,0,n] ∧
  NoOverflow [10,3,5,9,7,12+n] (wordPrefix q 6) 0 0

def SecondNongrowingPorts (q : Nat → Nat) (K : Nat) : Prop :=
  Admissible K q ∧ DecimalDigits.carry q K=0 ∧
  wordPrefix (nextColumns q K) 6=[5,1,12,14,3,6] ∧
  wordPrefix q 6=[2,10,15,16,11,2] ∧
  wordPrefix (DecimalDigits.carry q) 7=[0,0,1,1,1,1,0] ∧
  wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[0,1,1,1,1,0,1] ∧
  NoOverflow [5,1,12,14,3,6] (wordPrefix q 6) 0 0

def ThirdGrowingPorts
    (q : Nat → Nat) (K a b c w z m : Nat) : Prop :=
  Admissible K q ∧ 6≤K ∧ DecimalDigits.carry q K=1 ∧
  a<2 ∧ b<2 ∧ c<2 ∧ w<2 ∧ z<2 ∧ m<2 ∧
  wordPrefix (nextColumns q K) 6=[2,10,15,16,11,2] ∧
  wordPrefix q 6=[11,8+9*a,7+9*b,9+9*c,2+9*w,9*z] ∧
  wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,w,z] ∧
  wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[1,a,b,c,w,z,m] ∧
  (c=0 → b=0 ∧ w=0) ∧ z≤w ∧ SevenColumn.carry (9*z) m=z ∧
  OverflowTail [10,15,16,11,2] (segment q 1 5) 11 1 1

def ActualThirdGrowingHistory
    (t W : Nat) (d g : Nat → Nat) (K b c w z m : Nat) : Prop :=
  PreviousColumnRow t W d g K 1 ∧
  Canonical (orbit 196 t) d W ∧ 12≤W ∧
  wordPrefix (columnSum d W) 6=[2,10,15,16,11,2] ∧
  K+1=W ∧ 11≤K ∧
  ThirdGrowingPorts (columnSum g K) K 0 b c w z m ∧
  (K=11 → z=0 ∧ m=w)

def HighSixthNongrowingHistory
    (t W n : Nat) (d e : Nat → Nat) (K : Nat)
    (f : Nat → Nat) (J : Nat) (g : Nat → Nat) (L b c w z m : Nat) : Prop :=
  PreviousColumnRow t W d e K 0 ∧
  Canonical (orbit 196 t) d W ∧ 12≤W ∧ n<2 ∧
  wordPrefix (columnSum d W) 6=[10,3,5,9,7,12+n] ∧
  K=W ∧ FirstNongrowingPorts (columnSum e K) K n ∧
  PreviousColumnRow (t-1) K e f J 0 ∧ J=K ∧
  SecondNongrowingPorts (columnSum f J) J ∧
  ActualThirdGrowingHistory ((t-1)-1) J f g L b c w z m

private theorem one_one_nine_cell
    (x a b : Nat) (cell : uHighNgCell[NgCell] x 1 1 9 a b) :
    x=14 ∧ a=1 ∧ b=0 := by
  obtain ⟨boundX,_boundA,boundB,low,high,balance⟩ := cell
  have emission : 9=SevenColumn.lowDigit x 1+SevenColumn.lowDigit x b := by
    simp only [SevenColumn.lowDigit]
    omega
  obtain ⟨value,far,next⟩ := uHighNgNine[nine_one_one_ports]
    x b (by omega) (by omega) high.symm emission
  exact ⟨value,low.trans next,far⟩

private theorem first_nongrowing_source
    (q : Nat → Nat) (K n : Nat)
    (ad : Admissible K q) (room : 6≤K) (nBit : n<2)
    (mode : DecimalDigits.carry q K=0)
    (image : wordPrefix (nextColumns q K) 6=[10,3,5,9,7,12+n]) :
    FirstNongrowingPorts q K n := by
  have out0 : nextColumns q K 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have out1 : nextColumns q K 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have out2 : nextColumns q K 2=5 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have out3 : nextColumns q K 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have out4 : nextColumns q K 4=7 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) image
  have out5 : nextColumns q K 5=12+n :=
    congrArg (fun xs : List Nat => xs.getD 5 0) image
  have cell0 := uHighNgCell[ng_cell] q K 0 0 0 10 ad
    (by omega) mode rfl (by simpa only [Nat.sub_zero] using mode) out0
  obtain ⟨value0,upper1,low1⟩ := uHighNgCell[ng_old_inverse]
    (q 0) 0 0 10 (DecimalDigits.carry q 1)
    (DecimalDigits.carry q (K-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=5 := by simpa using value0
  have far1 : DecimalDigits.carry q (K-1)=0 := by simpa using upper1
  have cell1 := uHighNgCell[ng_cell] q K 1 0 0 3 ad
    (by omega) mode low1 far1 out1
  obtain ⟨value1,upper2,low2⟩ := uHighNgCell[ng_old_inverse]
    (q 1) 0 0 3 (DecimalDigits.carry q 2)
    (DecimalDigits.carry q (K-2)) cell1
    (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=1 := by simpa using value1
  have far2 : DecimalDigits.carry q (K-2)=1 := by simpa using upper2
  have cell2 := uHighNgCell[ng_cell] q K 2 0 1 5 ad
    (by omega) mode low2 far2 out2
  obtain ⟨value2,upper3,low3⟩ := uHighNgCell[ng_old_inverse]
    (q 2) 0 1 5 (DecimalDigits.carry q 3)
    (DecimalDigits.carry q (K-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  have q2 : q 2=12 := by simpa using value2
  have far3 : DecimalDigits.carry q (K-3)=1 := by simpa using upper3
  have cell3 := uHighNgCell[ng_cell] q K 3 1 1 9 ad
    (by omega) mode low3 far3 out3
  obtain ⟨q3,low4,far4⟩ := one_one_nine_cell (q 3)
    (DecimalDigits.carry q 4) (DecimalDigits.carry q (K-4)) cell3
  have cell4 := uHighNgCell[ng_cell] q K 4 1 0 7 ad
    (by omega) mode low4 far4 out4
  obtain ⟨value4,upper5,low5⟩ := uHighNgCell[ng_old_inverse]
    (q 4) 1 0 7 (DecimalDigits.carry q 5)
    (DecimalDigits.carry q (K-5)) cell4
    (by decide) (by decide) (by decide) (by decide)
  have q4 : q 4=3 := by simpa using value4
  have far5 : DecimalDigits.carry q (K-5)=0 := by simpa using upper5
  have cell5 := uHighNgCell[ng_cell] q K 5 0 0 (12+n) ad
    (by omega) mode low5 far5 out5
  obtain ⟨value5,upper6,low6⟩ := uHighNgCell[ng_old_inverse]
    (q 5) 0 0 (12+n) (DecimalDigits.carry q 6)
    (DecimalDigits.carry q (K-6)) cell5
    (by omega) (by omega) (by omega) (by decide)
  have q5 : q 5=6 := by
    rcases (show n=0 ∨ n=1 by omega) with h | h <;>
      rw [h] at value5 <;> omega
  have far6 : DecimalDigits.carry q (K-6)=n := by
    rcases (show n=0 ∨ n=1 by omega) with h | h <;>
      rw [h] at upper6 ⊢ <;> omega
  have sourceWord : wordPrefix q 6=[5,1,12,14,3,6] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [q0,q1,q2,q3,q4,q5]
  have lowerPorts : wordPrefix (DecimalDigits.carry q) 7=[0,0,0,1,1,0,0] := by
    change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,
      DecimalDigits.carry q 5,DecimalDigits.carry q 6]=_
    rw [low1,low2,low3,low4,low5,low6]
  have upperPorts :
      wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[0,0,1,1,0,0,n] := by
    change [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
      DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
      DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),
      DecimalDigits.carry q (K-6)]=_
    rw [mode,far1,far2,far3,far4,far5,far6]
  exact ⟨ad,mode,nBit,image,sourceWord,lowerPorts,upperPorts,
    nongrowing_prefix q K 6 _ ad room mode image⟩

private theorem second_nongrowing_source
    (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=0)
    (image : wordPrefix (nextColumns q K) 6=[5,1,12,14,3,6]) :
    SecondNongrowingPorts q K := by
  have out0 : nextColumns q K 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have out1 : nextColumns q K 1=1 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have out2 : nextColumns q K 2=12 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have out3 : nextColumns q K 3=14 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have out4 : nextColumns q K 4=3 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) image
  have out5 : nextColumns q K 5=6 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) image
  have cell0 := uHighNgCell[ng_cell] q K 0 0 0 5 ad
    (by omega) mode rfl (by simpa only [Nat.sub_zero] using mode) out0
  obtain ⟨value0,upper1,low1⟩ := uHighNgCell[ng_old_inverse]
    (q 0) 0 0 5 (DecimalDigits.carry q 1)
    (DecimalDigits.carry q (K-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  have q0 : q 0=2 := by simpa using value0
  have far1 : DecimalDigits.carry q (K-1)=1 := by simpa using upper1
  have cell1 := uHighNgCell[ng_cell] q K 1 0 1 1 ad
    (by omega) mode low1 far1 out1
  obtain ⟨value1,upper2,low2⟩ := uHighNgCell[ng_old_inverse]
    (q 1) 0 1 1 (DecimalDigits.carry q 2)
    (DecimalDigits.carry q (K-2)) cell1
    (by decide) (by decide) (by decide) (by decide)
  have q1 : q 1=10 := by simpa using value1
  have far2 : DecimalDigits.carry q (K-2)=1 := by simpa using upper2
  have cell2 := uHighNgCell[ng_cell] q K 2 1 1 12 ad
    (by omega) mode low2 far2 out2
  obtain ⟨value2,upper3,low3⟩ := uHighNgCell[ng_old_inverse]
    (q 2) 1 1 12 (DecimalDigits.carry q 3)
    (DecimalDigits.carry q (K-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  have q2 : q 2=15 := by simpa using value2
  have far3 : DecimalDigits.carry q (K-3)=1 := by simpa using upper3
  have cell3 := uHighNgCell[ng_cell] q K 3 1 1 14 ad
    (by omega) mode low3 far3 out3
  obtain ⟨value3,upper4,low4⟩ := uHighNgCell[ng_old_inverse]
    (q 3) 1 1 14 (DecimalDigits.carry q 4)
    (DecimalDigits.carry q (K-4)) cell3
    (by decide) (by decide) (by decide) (by decide)
  have q3 : q 3=16 := by simpa using value3
  have far4 : DecimalDigits.carry q (K-4)=1 := by simpa using upper4
  have cell4 := uHighNgCell[ng_cell] q K 4 1 1 3 ad
    (by omega) mode low4 far4 out4
  obtain ⟨value4,upper5,low5⟩ := uHighNgCell[ng_old_inverse]
    (q 4) 1 1 3 (DecimalDigits.carry q 5)
    (DecimalDigits.carry q (K-5)) cell4
    (by decide) (by decide) (by decide) (by decide)
  have q4 : q 4=11 := by simpa using value4
  have far5 : DecimalDigits.carry q (K-5)=0 := by simpa using upper5
  have cell5 := uHighNgCell[ng_cell] q K 5 1 0 6 ad
    (by omega) mode low5 far5 out5
  obtain ⟨value5,upper6,low6⟩ := uHighNgCell[ng_old_inverse]
    (q 5) 1 0 6 (DecimalDigits.carry q 6)
    (DecimalDigits.carry q (K-6)) cell5
    (by decide) (by decide) (by decide) (by decide)
  have q5 : q 5=2 := by simpa using value5
  have far6 : DecimalDigits.carry q (K-6)=1 := by simpa using upper6
  have sourceWord : wordPrefix q 6=[2,10,15,16,11,2] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [q0,q1,q2,q3,q4,q5]
  have lowerPorts : wordPrefix (DecimalDigits.carry q) 7=[0,0,1,1,1,1,0] := by
    change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,
      DecimalDigits.carry q 5,DecimalDigits.carry q 6]=_
    rw [low1,low2,low3,low4,low5,low6]
  have upperPorts :
      wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[0,1,1,1,1,0,1] := by
    change [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
      DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
      DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),
      DecimalDigits.carry q (K-6)]=_
    rw [mode,far1,far2,far3,far4,far5,far6]
  exact ⟨ad,mode,image,sourceWord,lowerPorts,upperPorts,
    nongrowing_prefix q K 6 _ ad room mode image⟩

theorem growing_two_ten_fifteen_sixteen_eleven_two_profile
    (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (image : wordPrefix (nextColumns q K) 6=[2,10,15,16,11,2]) :
    ∃ a b c w z m, ThirdGrowingPorts q K a b c w z m := by
  have frame := growing_prefix_frame 2 [10,15,16,11,2]
    q K ad (by change 6≤K; exact room) mode image
  have head : q 0=11 := frame.1
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head] <;> decide
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let w := DecimalDigits.carry q (K-4)
  let z := DecimalDigits.carry q (K-5)
  let m := DecimalDigits.carry q (K-6)
  have aBit : a<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
    change DecimalDigits.carry q (K-1)<2
    omega
  have bBit : b<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-2) (by omega)
    change DecimalDigits.carry q (K-2)<2
    omega
  have cBit : c<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
    change DecimalDigits.carry q (K-3)<2
    omega
  have wBit : w<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4)<2
    omega
  have zBit : z<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
    change DecimalDigits.carry q (K-5)<2
    omega
  have mBit : m<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
    change DecimalDigits.carry q (K-6)<2
    omega
  have out1 : nextColumns q K 1=10 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have out2 : nextColumns q K 2=15 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have out3 : nextColumns q K 3=16 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have out4 : nextColumns q K 4=11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) image
  have out5 : nextColumns q K 5=2 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) image
  obtain ⟨second,low2⟩ := growing_actual_interior_balance q K 1 2 8 1 ad
    (by decide) (by omega) mode (by decide) (by decide) (by decide)
    head low1 (by rw [show K-1+1=K by omega]; exact mode) out1
  change q 1=8+9*a at second
  change DecimalDigits.carry q 2=a at low2
  obtain ⟨third,low3⟩ := growing_actual_interior_balance q K 2 8 7 a ad
    (by decide) (by omega) mode (by decide) (by decide) aBit
    second low2 (by rw [show K-2+1=K-1 by omega]) out2
  change q 2=7+9*b at third
  change DecimalDigits.carry q 3=b at low3
  have reverse2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  rw [show K-1-2=K-3 by omega] at reverse2
  change b=SevenColumn.carry (q 2) c at reverse2
  rw [third] at reverse2
  have reverse3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  rw [show K-1-3=K-4 by omega] at reverse3
  change c=SevenColumn.carry (q 3) w at reverse3
  have emission3 := uHighNgCell[growing_emission] q K 3 ad
    (by decide) (by omega) mode
  rw [out3,low3,third] at emission3
  change 16=lowDigit (q 3) b+lowDigit (7+9*b) c at emission3
  have bound3 : q 3<19 := by
    have bound := ad.2.2.1 3 (by omega)
    omega
  obtain ⟨fourth,lowFourth,neutral⟩ :=
    uHighNgPlusNine[growing_plus_nine_balance] 7 b (q 3) c w
      bBit bound3 cBit wBit reverse2.symm emission3 reverse3.symm
  have low4 : DecimalDigits.carry q 4=c := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=c
    rw [low3]
    exact lowFourth
  obtain ⟨fifth,low5⟩ := growing_actual_interior_balance q K 4 9 2 c ad
    (by decide) (by omega) mode (by decide) (by decide) cBit
    fourth low4 (by rw [show K-4+1=K-3 by omega]) out4
  change q 4=2+9*w at fifth
  change DecimalDigits.carry q 5=w at low5
  have reverse4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega] at reverse4
  change w=SevenColumn.carry (q 4) z at reverse4
  rw [fifth] at reverse4
  have reverse5 := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).2
  rw [show K-1-5=K-6 by omega] at reverse5
  change z=SevenColumn.carry (q 5) m at reverse5
  have emission5 := uHighNgCell[growing_emission] q K 5 ad
    (by decide) (by omega) mode
  rw [out5,low5,fifth] at emission5
  change 2=lowDigit (q 5) w+lowDigit (2+9*w) z at emission5
  have bound5 : q 5<19 := by
    have bound := ad.2.2.1 5 (by omega)
    omega
  obtain ⟨sixth,lowSixth,order⟩ := growing_equal_balance 2 w (q 5) z m
    wBit bound5 zBit mBit reverse4.symm emission5 reverse5.symm
  have low6 : DecimalDigits.carry q 6=z := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=z
    rw [low5]
    exact lowSixth
  have terminal : SevenColumn.carry (9*z) m=z := by
    rw [sixth] at reverse5
    exact reverse5.symm
  have sourceWord : wordPrefix q 6=[11,8+9*a,7+9*b,9+9*c,2+9*w,9*z] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [head,second,third,fourth,fifth,sixth]
  have lowerPorts : wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,w,z] := by
    change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,
      DecimalDigits.carry q 5,DecimalDigits.carry q 6]=_
    rw [low1,low2,low3,low4,low5,low6]
  have upperPorts :
      wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[1,a,b,c,w,z,m] := by
    change [DecimalDigits.carry q K,a,b,c,w,z,m]=_
    rw [mode]
  exact ⟨a,b,c,w,z,m,ad,room,mode,aBit,bBit,cBit,wBit,zBit,mBit,
    image,sourceWord,lowerPorts,upperPorts,neutral,order,terminal,frame.2⟩

private theorem image_six
    (q r : Nat → Nat) (K W : Nat) (room : 6≤W)
    (columns : ∀ i, i<W → nextColumns q K i=r i) :
    wordPrefix (nextColumns q K) 6=wordPrefix r 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [r 0,r 1,r 2,r 3,r 4,r 5]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]

private theorem selected_width
    (q : Nat → Nat) (K b c w z m : Nat)
    (profile : ThirdGrowingPorts q K 0 b c w z m) :
    11≤K ∧ (K=11 → z=0 ∧ m=w) := by
  obtain ⟨ad,room,_mode,_aBit,bBit,cBit,wBit,zBit,_mBit,
    _image,sourceWord,lower,upper,_neutral,order,_terminal,_tail⟩ := profile
  have first : q 0=11 := congrArg (fun xs : List Nat => xs.getD 0 0) sourceWord
  have second : q 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) sourceWord
  have third : q 2=7+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) sourceWord
  have fourth : q 3=9+9*c := congrArg (fun xs : List Nat => xs.getD 3 0) sourceWord
  have fifth : q 4=2+9*w := congrArg (fun xs : List Nat => xs.getD 4 0) sourceWord
  have sixth : q 5=9*z := congrArg (fun xs : List Nat => xs.getD 5 0) sourceWord
  have wide : 11≤K := by
    apply Classical.byContradiction
    intro small
    have widthCases : K=6 ∨ K=7 ∨ K=8 ∨ K=9 ∨ K=10 := by omega
    rcases widthCases with k6 | k7 | k8 | k9 | k10
    · have reflection := ad.2.2.2.1 0 (by omega)
      rw [show K-1-0=5 by omega,first,sixth] at reflection
      omega
    · have reflection := ad.2.2.2.1 1 (by omega)
      rw [show K-1-1=5 by omega,second,sixth] at reflection
      omega
    · have reflection := ad.2.2.2.1 2 (by omega)
      rw [show K-1-2=5 by omega,third,sixth] at reflection
      omega
    · have reflection := ad.2.2.2.1 3 (by omega)
      rw [show K-1-3=5 by omega,fourth,sixth] at reflection
      have even := ad.2.2.2.2 4 (by omega) (by omega)
      rw [fifth] at even
      omega
    · have reflection := ad.2.2.2.1 4 (by omega)
      rw [show K-1-4=5 by omega,fifth,sixth] at reflection
      omega
  refine ⟨wide,?_⟩
  intro k11
  have even := ad.2.2.2.2 5 (by omega) (by omega)
  rw [sixth] at even
  have zZero : z=0 := by omega
  have low5 : DecimalDigits.carry q 5=w :=
    congrArg (fun xs : List Nat => xs.getD 5 0) lower
  have far6 : DecimalDigits.carry q (K-6)=m :=
    congrArg (fun xs : List Nat => xs.getD 6 0) upper
  rw [show K-6=5 by omega,low5] at far6
  exact ⟨zZero,far6.symm⟩

theorem actual_two_ten_fifteen_sixteen_eleven_two_growing_history
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[2,10,15,16,11,2]) :
    ∃ g K b c w z m, ActualThirdGrowingHistory t W d g K b c w z m := by
  have second : columnSum d W 1=10 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have fifth : columnSum d W 4=11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have currentWide : 7≤W := by
    by_cases short : W=6
    · have reflection := DecimalDigits.columnSum_symmetric d W 1 (by omega)
      rw [show W-1-1=4 by omega,second,fifth] at reflection
      omega
    · omega
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨g,K,canG,widthG,columnsG⟩ :=
    ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum g K
  have ad : Admissible K q := canonical_admissible _ _ _ canG
  change nextWidth q K=W at widthG
  have maximum : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have roomG : 6≤K := by omega
  have image := (image_six q (columnSum d W) K W room columnsG).trans word
  by_cases zero : DecimalDigits.carry q K=0
  · have firstFour := congrArg (fun xs : List Nat => xs.take 4) image
    change wordPrefix (nextColumns q K) 4=[2,10,15,16] at firstFour
    have no := nongrowing_prefix q K 4 [2,10,15,16] ad (by omega) zero firstFour
    have sourceWord :=
      uHighNgSmall[two_ten_fifteen_sixteen_nongrowing_source] _ no
    exact False.elim (uHighNgSmall[actual_one_five_seven_eighteen_impossible]
      (t-1) K g (by omega) canG sourceWord)
  · have bound := DecimalDigits.carry_bounded q K ad.2.2.1 K (by omega)
    have mode : DecimalDigits.carry q K=1 := by omega
    have row : PreviousColumnRow t W d g K 1 := ⟨canG,widthG,columnsG,mode⟩
    have width : K+1=W := by
      unfold nextWidth at widthG
      rw [mode] at widthG
      exact widthG
    obtain ⟨a,b,c,w,z,m,profile⟩ :=
      growing_two_ten_fifteen_sixteen_eleven_two_profile q K ad roomG mode image
    have retainedProfile := profile
    obtain ⟨_ad,_room,_mode,aBit,_bBit,_cBit,_wBit,_zBit,_mBit,
      _image,sourceWord,_rest⟩ := profile
    have aZero : a=0 := by
      by_cases zeroA : a=0
      · exact zeroA
      · have oneA : a=1 := by omega
        have firstTwo := congrArg (fun xs : List Nat => xs.take 2) sourceWord
        change wordPrefix (columnSum g K) 2=[11,8+9*a] at firstTwo
        rw [oneA] at firstTwo
        change wordPrefix (columnSum g K) 2=[11,17] at firstTwo
        exact False.elim
          (actual_eleven_seventeen_impossible (t-1) K g (by omega) canG firstTwo)
    have selected : ThirdGrowingPorts q K 0 b c w z m := by
      simpa only [aZero] using retainedProfile
    obtain ⟨wide,center⟩ := selected_width q K b c w z m selected
    exact ⟨g,K,b,c,w,z,m,row,can,by omega,word,width,wide,selected,center⟩

theorem refine_supplied_nongrowing
    (t W n : Nat) (d e : Nat → Nat) (K : Nat)
    (room : 6≤W) (nBit : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,3,5,9,7,12+n])
    (previous : PreviousColumnRow t W d e K 0) :
    ∃ f J g L b c w z m,
      HighSixthNongrowingHistory t W n d e K f J g L b c w z m := by
  have canE := previous.1
  have widthE := previous.2.1
  have columnsE := previous.2.2.1
  have modeE := previous.2.2.2
  let q := columnSum e K
  have adE : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at widthE
  change DecimalDigits.carry q K=0 at modeE
  have sameE : K=W := by
    unfold nextWidth at widthE
    rw [modeE] at widthE
    exact widthE
  have roomE : 6≤K := by omega
  have imageE := (image_six q (columnSum d W) K W room columnsE).trans word
  have firstPorts := first_nongrowing_source q K n adE roomE nBit modeE imageE
  have sourceE := firstPorts.2.2.2.2.1
  have firstFour := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,1,12,14] at firstFour
  obtain ⟨f,J,canF,sameF,widthF,columnsF,modeF,_noFour⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 1 12 14 e (by omega) canE firstFour
      (uHighNgTail[four_forward_nongrowing] 5 1 12 14
        (by decide) (by decide)
        (Actual196BSecondNongrowingRootOneLowNineThirteenBZeroTailModes.five_one_growing_impossible
          12 14))
  have previousF : PreviousColumnRow (t-1) K e f J 0 :=
    ⟨canF,widthF,columnsF,modeF⟩
  let r := columnSum f J
  have adF : Admissible J r := canonical_admissible _ _ _ canF
  have imageF := (image_six r (columnSum e K) J K roomE columnsF).trans sourceE
  have secondPorts := second_nongrowing_source r J adF (by omega) modeF imageF
  have sourceF := secondPorts.2.2.2.1
  obtain ⟨g,L,b,c,w,z,m,thirdHistory⟩ :=
    actual_two_ten_fifteen_sixteen_eleven_two_growing_history
      ((t-1)-1) J f (by omega) canF sourceF
  have wideJ := thirdHistory.2.2.1
  exact ⟨f,J,g,L,b,c,w,z,m,previous,can,by omega,nBit,word,sameE,
    firstPorts,previousF,sameF,secondPorts,thirdHistory⟩

end P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory

#print axioms P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory.growing_two_ten_fifteen_sixteen_eleven_two_profile
#print axioms P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory.actual_two_ten_fifteen_sixteen_eleven_two_growing_history
#print axioms P196.Actual196NongrowthAdjacency.TenThreeFiveNineSevenHighSixthNongrowingHistory.refine_supplied_nongrowing
