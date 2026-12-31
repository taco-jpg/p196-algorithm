import Lean
import P196.Actual196NongrowthAdjacency.C01FinalRowHistory
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! Source-only SAME actual C01 fourth-eight/zero-fifth history.
The actual bridge and head-ten growing calculation are attributed specializations
of Native112 and Native111. The accepted second/third actual bridges and scalar
cell theorems are called directly, with zero utility-reproof credit.
The terminal [1,5,10,10,9,10+r] remains for the separately owned continuation. -/
namespace P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "c01EightHistory[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.C01FinalRowHistory
  let space := `P196.Actual196NongrowthAdjacency.C01FinalRowHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "c01EightBase[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory
  let space := `P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "c01EightCell[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem zero_eight_growing_dead
    (r : Nat) (s : List Nat) (tail : OverflowTail [4,6,8,0,6+9*r] s 9 0 1) : False := by
  obtain ⟨A,a,_s1,_list1,hA,ha,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,_s2,_list2,hB,hb,reverseA,third,tail2⟩ := overflow_uncons tail1
  have aOne : a=1 := by
    simp only [SevenColumn.carry] at outer
    omega
  have valueA : A=14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseA second
    omega
  rw [valueA] at third reverseA
  rw [aOne] at reverseA
  change 6=lowDigit B 1+lowDigit 14 b at third
  obtain ⟨C,c,_s3,_list3,hC,hc,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨valueB,lowerB⟩ := growing_source_balance 5 1 1 B b c
    (by decide) (by decide) (by decide) hB hb hc reverseA third reverseB
  rw [valueA] at fourth
  change 8=lowDigit C (SevenColumn.carry B 1)+lowDigit B c at fourth
  rw [lowerB,valueB] at fourth
  rw [valueB] at reverseB
  obtain ⟨D,d,_s4,_list4,_hD,hd,reverseC,fifth,tail4⟩ := overflow_uncons tail3
  obtain ⟨valueC,lowerC⟩ := growing_source_balance 1 7 b C c d
    (by decide) (by decide) hb hC hc hd reverseB fourth reverseC
  rw [valueA] at fifth
  change 0=lowDigit D (SevenColumn.carry C (SevenColumn.carry B 1))+lowDigit C d at fifth
  rw [lowerB,lowerC,valueC] at fifth
  rw [valueC] at reverseC
  have bounds := growing_output_bounds 7 c 0 D d hc hd reverseC fifth
  omega

private theorem first_previous
    (t W r : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,8,0,6+9*r]) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
      NoOverflow [10,4,6,8,0,6+9*r] (wordPrefix (columnSum e K) 6) 0 0 := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns⟩ :=
    ZeroGapASecondActual.previous_columns t W d positive can
  have ad := canonical_admissible _ _ _ ce
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 6≤K := by omega
  have image := (c01EightBase[image_six]
    (columnSum e K) K W d (by omega) columns).trans word
  have mode : DecimalDigits.carry (columnSum e K) K=0 := by
    apply Decidable.byContradiction
    intro notZero
    have bit := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1 K (by omega)
    have one : DecimalDigits.carry (columnSum e K) K=1 := by omega
    have headEq := congrArg (fun xs : List Nat => xs.headD 0) image
    change nextColumns (columnSum e K) K 0=10 at headEq
    have emitted := folded_emission_overflow (columnSum e K) K 0 ad.1 one
    have headImage : nextColumns (columnSum e K) K 0=1+lowDigit (columnSum e K 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,one,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using emitted
    have headBound := ad.2.2.1 0 ad.1
    have headValue : columnSum e K 0=9 := by
      simp only [SevenColumn.lowDigit,Nat.add_zero] at headImage
      omega
    have tail := actual_overflowTail (columnSum e K) K 1 5 ad
      (by decide) (by omega) one
    rw [Nat.sub_self,show K-1+1=K by omega,one] at tail
    change OverflowTail (segment (nextColumns (columnSum e K) K) 1 5)
      (segment (columnSum e K) 1 5) (columnSum e K 0)
      (SevenColumn.carry (columnSum e K 0) 0) 1 at tail
    have rest := congrArg List.tail image
    change segment (nextColumns (columnSum e K) K) 1 5=[4,6,8,0,6+9*r] at rest
    rw [rest,headValue] at tail
    exact zero_eight_growing_dead r _ tail
  have sameWidth : K=W := by simpa [nextWidth,mode] using width
  have step : PreviousColumnRow t W d e K 0 := ⟨ce,width,columns,mode⟩
  exact ⟨e,K,step,sameWidth,
    c01EightBase[step_six_no] t W K d e _ (by omega) sourceRoom step word⟩

private theorem first_ng_source
    (r : Nat) (hr : r<2) (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (zero : DecimalDigits.carry q K=0)
    (word : wordPrefix (nextColumns q K) 6=[10,4,6,8,0,6+9*r]) :
    wordPrefix q 6=[5,2,3,4,0,3+4*r] := by
  have y0 : nextColumns q K 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have y1 : nextColumns q K 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have y2 : nextColumns q K 2=6 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  have y3 : nextColumns q K 3=8 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have y4 : nextColumns q K 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have y5 : nextColumns q K 5=6+9*r :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  have cell0 := c01EightCell[ng_cell] q K 0 0 0 (10)
    ad (by omega) zero rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell0
      (by decide) (by decide) (by decide) (by decide)
  change q 0=5 at source0
  change DecimalDigits.carry q 1=0 at low1
  change DecimalDigits.carry q (K-1)=0 at far1
  have cell1 := c01EightCell[ng_cell] q K 1 0 0 (4)
    ad (by omega) zero low1 far1 y1
  obtain ⟨source1,far2,low2⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell1
      (by decide) (by decide) (by decide) (by decide)
  change q 1=2 at source1
  change DecimalDigits.carry q 2=0 at low2
  change DecimalDigits.carry q (K-2)=0 at far2
  have cell2 := c01EightCell[ng_cell] q K 2 0 0 (6)
    ad (by omega) zero low2 far2 y2
  obtain ⟨source2,far3,low3⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
  change q 2=3 at source2
  change DecimalDigits.carry q 3=0 at low3
  change DecimalDigits.carry q (K-3)=0 at far3
  have cell3 := c01EightCell[ng_cell] q K 3 0 0 (8)
    ad (by omega) zero low3 far3 y3
  obtain ⟨source3,far4,low4⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell3
      (by decide) (by decide) (by decide) (by decide)
  change q 3=4 at source3
  change DecimalDigits.carry q 4=0 at low4
  change DecimalDigits.carry q (K-4)=0 at far4
  have cell4 := c01EightCell[ng_cell] q K 4 0 0 (0)
    ad (by omega) zero low4 far4 y4
  obtain ⟨source4,low5,far5⟩ :=
    c01EightCell[ng_zero_zero_zero] (q 4) (DecimalDigits.carry q 5)
      (DecimalDigits.carry q (K-5)) cell4
  change q 4=0 at source4
  change DecimalDigits.carry q 5=0 at low5
  change DecimalDigits.carry q (K-5)=0 at far5
  have cell5 := c01EightCell[ng_cell] q K 5 0 0 (6+9*r)
    ad (by omega) zero low5 far5 y5
  have inverse5 := c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell5
    (by omega) (by omega) (by omega) (by decide)
  have source5 : q 5=3+4*r := by
    rcases (show r=0 ∨ r=1 by omega) with h | h
    · simpa only [h] using inverse5.1
    · simpa only [h] using inverse5.1
  change [q 0,q 1,q 2,q 3,q 4,q 5]=[5,2,3,4,0,3+4*r]
  rw [source0,source1,source2,source3,source4,source5]

private theorem second_ng_source
    (r : Nat) (hr : r<2) (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (zero : DecimalDigits.carry q K=0)
    (word : wordPrefix (nextColumns q K) 6=[5,2,3,4,0,3+4*r]) :
    wordPrefix q 6=[2,11,1,2,0,1+2*r] := by
  have y0 : nextColumns q K 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have y1 : nextColumns q K 1=2 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have y2 : nextColumns q K 2=3 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  have y3 : nextColumns q K 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have y4 : nextColumns q K 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have y5 : nextColumns q K 5=3+4*r :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  have cell0 := c01EightCell[ng_cell] q K 0 0 0 (5)
    ad (by omega) zero rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell0
      (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at source0
  change DecimalDigits.carry q 1=0 at low1
  change DecimalDigits.carry q (K-1)=1 at far1
  have cell1 := c01EightCell[ng_cell] q K 1 0 1 (2)
    ad (by omega) zero low1 far1 y1
  obtain ⟨source1,far2,low2⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell1
      (by decide) (by decide) (by decide) (by decide)
  change q 1=11 at source1
  change DecimalDigits.carry q 2=1 at low2
  change DecimalDigits.carry q (K-2)=0 at far2
  have cell2 := c01EightCell[ng_cell] q K 2 1 0 (3)
    ad (by omega) zero low2 far2 y2
  obtain ⟨source2,far3,low3⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
  change q 2=1 at source2
  change DecimalDigits.carry q 3=0 at low3
  change DecimalDigits.carry q (K-3)=0 at far3
  have cell3 := c01EightCell[ng_cell] q K 3 0 0 (4)
    ad (by omega) zero low3 far3 y3
  obtain ⟨source3,far4,low4⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell3
      (by decide) (by decide) (by decide) (by decide)
  change q 3=2 at source3
  change DecimalDigits.carry q 4=0 at low4
  change DecimalDigits.carry q (K-4)=0 at far4
  have cell4 := c01EightCell[ng_cell] q K 4 0 0 (0)
    ad (by omega) zero low4 far4 y4
  obtain ⟨source4,low5,far5⟩ :=
    c01EightCell[ng_zero_zero_zero] (q 4) (DecimalDigits.carry q 5)
      (DecimalDigits.carry q (K-5)) cell4
  change q 4=0 at source4
  change DecimalDigits.carry q 5=0 at low5
  change DecimalDigits.carry q (K-5)=0 at far5
  have cell5 := c01EightCell[ng_cell] q K 5 0 0 (3+4*r)
    ad (by omega) zero low5 far5 y5
  have inverse5 := c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell5
    (by omega) (by omega) (by omega) (by decide)
  have source5 : q 5=1+2*r := by
    rcases (show r=0 ∨ r=1 by omega) with h | h
    · simpa only [h] using inverse5.1
    · simpa only [h] using inverse5.1
  change [q 0,q 1,q 2,q 3,q 4,q 5]=[2,11,1,2,0,1+2*r]
  rw [source0,source1,source2,source3,source4,source5]

private theorem third_ng_source
    (r : Nat) (hr : r<2) (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (zero : DecimalDigits.carry q K=0)
    (word : wordPrefix (nextColumns q K) 6=[2,11,1,2,0,1+2*r]) :
    wordPrefix q 6=[1,5,10,10,9,10+r] := by
  have y0 : nextColumns q K 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have y1 : nextColumns q K 1=11 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have y2 : nextColumns q K 2=1 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  have y3 : nextColumns q K 3=2 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have y4 : nextColumns q K 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have y5 : nextColumns q K 5=1+2*r :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  have cell0 := c01EightCell[ng_cell] q K 0 0 0 (2)
    ad (by omega) zero rfl (by simpa only [Nat.sub_zero] using zero) y0
  obtain ⟨source0,far1,low1⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell0
      (by decide) (by decide) (by decide) (by decide)
  change q 0=1 at source0
  change DecimalDigits.carry q 1=0 at low1
  change DecimalDigits.carry q (K-1)=0 at far1
  have cell1 := c01EightCell[ng_cell] q K 1 0 0 (11)
    ad (by omega) zero low1 far1 y1
  obtain ⟨source1,far2,low2⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell1
      (by decide) (by decide) (by decide) (by decide)
  change q 1=5 at source1
  change DecimalDigits.carry q 2=0 at low2
  change DecimalDigits.carry q (K-2)=1 at far2
  have cell2 := c01EightCell[ng_cell] q K 2 0 1 (1)
    ad (by omega) zero low2 far2 y2
  obtain ⟨source2,far3,low3⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell2
      (by decide) (by decide) (by decide) (by decide)
  change q 2=10 at source2
  change DecimalDigits.carry q 3=1 at low3
  change DecimalDigits.carry q (K-3)=1 at far3
  have cell3 := c01EightCell[ng_cell] q K 3 1 1 (2)
    ad (by omega) zero low3 far3 y3
  obtain ⟨source3,far4,low4⟩ :=
    c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell3
      (by decide) (by decide) (by decide) (by decide)
  change q 3=10 at source3
  change DecimalDigits.carry q 4=1 at low4
  change DecimalDigits.carry q (K-4)=1 at far4
  have cell4 := c01EightCell[ng_cell] q K 4 1 1 (0)
    ad (by omega) zero low4 far4 y4
  obtain ⟨source4,low5,far5⟩ :=
    c01EightCell[ng_one_one_zero] (q 4) (DecimalDigits.carry q 5)
      (DecimalDigits.carry q (K-5)) cell4
  change q 4=9 at source4
  change DecimalDigits.carry q 5=1 at low5
  change DecimalDigits.carry q (K-5)=1 at far5
  have cell5 := c01EightCell[ng_cell] q K 5 1 1 (1+2*r)
    ad (by omega) zero low5 far5 y5
  have inverse5 := c01EightCell[ng_old_inverse] _ _ _ _ _ _ cell5
    (by omega) (by omega) (by omega) (by decide)
  have source5 : q 5=10+r := by
    rcases (show r=0 ∨ r=1 by omega) with h | h
    · simpa only [h] using inverse5.1
    · simpa only [h] using inverse5.1
  change [q 0,q 1,q 2,q 3,q 4,q 5]=[1,5,10,10,9,10+r]
  rw [source0,source1,source2,source3,source4,source5]

def ZeroEightThreeStepHistory (t W r : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ r<2 ∧
  wordPrefix (columnSum d W) 6=[10,4,6,8,0,6+9*r] ∧
  7≤W ∧ 4≤t ∧
  ∃ a A b B c C,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[5,2,3,4,0,3+4*r] ∧
    NoOverflow [10,4,6,8,0,6+9*r] (wordPrefix (columnSum a A) 6) 0 0 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,11,1,2,0,1+2*r] ∧
    NoOverflow [5,2,3,4,0,3+4*r] (wordPrefix (columnSum b B) 6) 0 0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,5,10,10,9,10+r] ∧
    NoOverflow [2,11,1,2,0,1+2*r] (wordPrefix (columnSum c C) 6) 0 0

theorem actual_zero_eight_three_step_history
    (t W r : Nat) (d : Nat → Nat) (room : 6≤W) (hr : r<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,8,0,6+9*r]) :
    ZeroEightThreeStepHistory t W r d := by
  have second : columnSum d W 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have fifth : columnSum d W 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have wide : 7≤W := by
    apply Nat.le_of_not_lt
    intro small
    have reflection := (canonical_admissible _ _ _ can).2.2.2.1 1 (by omega)
    rw [show W-1-1=4 by omega,second,fifth] at reflection
    omega
  obtain ⟨a,A,stepA,widthA,noA⟩ := first_previous t W r d wide can word
  have imageA := (c01EightBase[image_six]
    (columnSum a A) A W d (by omega) stepA.2.2.1).trans word
  have wordA := first_ng_source r hr (columnSum a A) A
    (canonical_admissible _ _ _ stepA.1) (by omega) stepA.2.2.2 imageA
  obtain ⟨b,B,stepB,widthB,noB⟩ :=
    c01EightHistory[five_two_previous_six]
      (t-1) A 3 4 0 (3+4*r) a (by omega) stepA.1 wordA
  have imageB := (c01EightBase[image_six]
    (columnSum b B) B A a (by omega) stepB.2.2.1).trans wordA
  have wordB := second_ng_source r hr (columnSum b B) B
    (canonical_admissible _ _ _ stepB.1) (by omega) stepB.2.2.2 imageB
  obtain ⟨c,C,stepC,widthC,noC⟩ :=
    c01EightHistory[two_eleven_previous_six]
      ((t-1)-1) B 1 2 0 (1+2*r) b (by omega) stepB.1 wordB
  have imageC := (c01EightBase[image_six]
    (columnSum c C) C B b (by omega) stepC.2.2.1).trans wordB
  have wordC := third_ng_source r hr (columnSum c C) C
    (canonical_admissible _ _ _ stepC.1) (by omega) stepC.2.2.2 imageC
  have positiveC := actual_width_four_positive (((t-1)-1)-1) C c (by omega) stepC.1
  refine ⟨can,hr,word,wide,by omega,a,A,b,B,c,C,stepA,widthA,wordA,noA,
    stepB,widthB,wordB,noB,stepC,widthC,wordC,noC⟩

#print axioms actual_zero_eight_three_step_history
end P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory
