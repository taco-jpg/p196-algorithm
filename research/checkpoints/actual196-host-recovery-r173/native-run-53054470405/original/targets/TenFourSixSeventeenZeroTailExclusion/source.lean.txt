import Lean
import P196.Actual196TwoFourteenPZeroAOneBandPZeroOneReturn
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! Source-only exclusion of the correlated zero-fifth/fourth-seventeen C01 source.
The three existing actual four-column predecessors are reused on their SAME
witnesses. Only their physical fifth/sixth cells and final growing contradiction
are added; the older guarded fifth-range theorem is not applied outside its guard.
-/
namespace P196.Actual196NongrowthAdjacency.TenFourSixSeventeenZeroTailExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "c01ZeroReturn[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneBandPZeroOneReturn
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "c01ZeroReturnTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem one_five_ten_eleven_twelve_small_growing_dead
    (r : Nat) (hr : r<2) (s : List Nat)
    (tail : OverflowTail [5,10,11,12,r] s 10 1 1) : False := by
  obtain ⟨A,a,_s1,_list1,hA,ha,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,_s2,_list2,hB,hb,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,c,_s3,_list3,hC,hc,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨D,u,_s4,_list4,hD,hu,reverseC,fifth,tail4⟩ := overflow_uncons tail3
  obtain ⟨E,v,_s5,_list5,_hE,hv,reverseD,sixth,_tail5⟩ := overflow_uncons tail4
  have first := growing_source_balance 1 4 1 A a b
    (by decide) (by decide) (by decide) hA ha hb outer second reverseA
  rw [first.1] at reverseA
  rw [first.2,first.1] at third
  have middle := growing_source_balance 4 6 a B b c
    (by decide) (by decide) ha hB hb hc reverseA third reverseB
  rw [middle.1] at reverseB
  rw [first.2,middle.2,middle.1] at fourth
  have next := growing_source_balance 6 5 b C c u
    (by decide) (by decide) hb hC hc hu reverseB fourth reverseC
  rw [next.1] at reverseC
  rw [first.2,middle.2,next.2,next.1] at fifth
  have last := growing_source_balance 5 7 c D u v
    (by decide) (by decide) hc hD hu hv reverseC fifth reverseD
  rw [last.1] at reverseD
  rw [first.2,middle.2,next.2,last.2,last.1] at sixth
  have bound := (growing_output_bounds 7 u r E v hu hv reverseD sixth).1
  omega

private theorem actual_one_five_ten_eleven_twelve_small_impossible
    (t W r : Nat) (d : Nat → Nat) (room : 6≤W) (hr : r<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,11,12,r]) : False := by
  have first : columnSum d W 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have second : columnSum d W 1=5 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have fifth : columnSum d W 4=12 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have adCurrent := canonical_admissible _ _ _ can
  have notSix : W≠6 := by
    intro six
    have reflection := adCurrent.2.2.2.1 1 (by omega)
    rw [show W-1-1=4 by omega,second,fifth] at reflection
    omega
  have currentRoom : 7≤W := by omega
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,width,maps,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sourceWidth : K+1=W := by simpa [nextWidth,mode] using width
  have ad := canonical_admissible _ _ _ canE
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=[1,5,10,11,12,r] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [maps 0 (by omega),maps 1 (by omega),maps 2 (by omega),
      maps 3 (by omega),maps 4 (by omega),maps 5 (by omega)]
    exact word
  have four := congrArg (fun xs : List Nat => xs.take 4) image
  change wordPrefix (nextColumns (columnSum e K) K) 4=[1,5,10,11] at four
  have head := (growing_four_frame 1 5 10 11
    (by decide) (by decide) (columnSum e K) K ad (by omega) mode four).1
  have tail := actual_overflowTail (columnSum e K) K 1 5 ad
    (by decide) (by omega) mode
  rw [Nat.sub_self,show K-1+1=K by omega,mode] at tail
  change OverflowTail (segment (nextColumns (columnSum e K) K) 1 5)
    (segment (columnSum e K) 1 5) (columnSum e K 0)
    (SevenColumn.carry (columnSum e K 0) 0) 1 at tail
  have rest := congrArg List.tail image
  change segment (nextColumns (columnSum e K) K) 1 5=[5,10,11,12,r] at rest
  rw [rest,head] at tail
  exact one_five_ten_eleven_twelve_small_growing_dead r hr _ tail


theorem actual_ten_four_six_seventeen_zero_tail_impossible
    (t W r : Nat) (d : Nat → Nat) (room : 6≤W) (hr : r<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,17,0,6+9*r]) : False := by
  have fourQ := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[10,4,6,17] at fourQ
  have fourthQ : columnSum d W 3=17 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have fifthQ : columnSum d W 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have sixthQ : columnSum d W 5=6+9*r :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  obtain ⟨a,A,stepA,_smallA⟩ :=
    c01ZeroReturn[actual_pzero_one_Q_step] t W d (by omega) can fourQ
  obtain ⟨canA,widthA,_nextA,mapsA,zeroA,_currentA,wordA,_noA⟩ := stepA
  have roomA : 6≤A := by omega
  have adA := canonical_admissible _ _ _ canA
  have fourthA : columnSum a A 3=8 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) wordA
  have lowA := c01ZeroReturn[four_prefix_carry_values] (columnSum a A) 5 2 3 8 wordA
  have lowA3 : DecimalDigits.carry (columnSum a A) 3=0 := lowA.1
  have lowA4 : DecimalDigits.carry (columnSum a A) 4=0 := lowA.2
  have highA4 : DecimalDigits.carry (columnSum a A) (A-4)=1 :=
    c01ZeroReturn[reverse_four_from_fixed_column] (columnSum a A) A 8 0 17 1
      adA (by omega) zeroA fourthA lowA3 ((mapsA 3 (by omega)).trans fourthQ)
      (by intro z hz he; simp only [SevenColumn.lowDigit] at he; omega)
  have cellA4 := c01ZeroReturnTen[ng_cell] (columnSum a A) A 4 0 1 0
    adA (by omega) zeroA lowA4 highA4 ((mapsA 4 (by omega)).trans fifthQ)
  obtain ⟨valueA4,lowA5,highA5⟩ :=
    c01ZeroReturnTen[ng_zero_one_zero] (columnSum a A 4)
      (DecimalDigits.carry (columnSum a A) 5)
      (DecimalDigits.carry (columnSum a A) (A-5)) cellA4
  have cellA5 := c01ZeroReturnTen[ng_cell] (columnSum a A) A 5 1 0 (6+9*r)
    adA (by omega) zeroA lowA5 highA5 ((mapsA 5 (by omega)).trans sixthQ)
  have inverseA5 := c01ZeroReturnTen[ng_old_inverse] (columnSum a A 5) 1 0 (6+9*r)
    (DecimalDigits.carry (columnSum a A) 6)
    (DecimalDigits.carry (columnSum a A) (A-6)) cellA5
    (by omega) (by omega) (by omega) (by decide)
  have valueA5 : columnSum a A 5=2+5*r := by
    rcases (show r=0 ∨ r=1 by omega) with h | h
    · simpa only [h] using inverseA5.1
    · simpa only [h] using inverseA5.1

  obtain ⟨b,B,stepB,_smallB⟩ :=
    c01ZeroReturn[actual_pzero_one_S_step] (t-1) A a (by omega) canA wordA
  obtain ⟨canB,widthB,_nextB,mapsB,zeroB,_currentB,wordB,_noB⟩ := stepB
  have roomB : 6≤B := by omega
  have adB := canonical_admissible _ _ _ canB
  have fourthB : columnSum b B 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) wordB
  have lowB := c01ZeroReturn[four_prefix_carry_values] (columnSum b B) 2 11 1 4 wordB
  have lowB3 : DecimalDigits.carry (columnSum b B) 3=0 := lowB.1
  have lowB4 : DecimalDigits.carry (columnSum b B) 4=0 := lowB.2
  have highB4 : DecimalDigits.carry (columnSum b B) (B-4)=0 :=
    c01ZeroReturn[reverse_four_from_fixed_column] (columnSum b B) B 4 0 8 0
      adB (by omega) zeroB fourthB lowB3 ((mapsB 3 (by omega)).trans fourthA)
      (by intro z hz he; simp only [SevenColumn.lowDigit] at he; omega)
  have cellB4 := c01ZeroReturnTen[ng_cell] (columnSum b B) B 4 0 0 10
    adB (by omega) zeroB lowB4 highB4 ((mapsB 4 (by omega)).trans valueA4)
  have inverseB4 := c01ZeroReturnTen[ng_old_inverse] (columnSum b B 4) 0 0 10
    (DecimalDigits.carry (columnSum b B) 5)
    (DecimalDigits.carry (columnSum b B) (B-5)) cellB4
    (by decide) (by decide) (by decide) (by decide)
  have valueB4 : columnSum b B 4=5 := inverseB4.1
  have highB5 : DecimalDigits.carry (columnSum b B) (B-5)=0 := inverseB4.2.1
  have lowB5 : DecimalDigits.carry (columnSum b B) 5=0 := inverseB4.2.2
  have cellB5 := c01ZeroReturnTen[ng_cell] (columnSum b B) B 5 0 0 (2+5*r)
    adB (by omega) zeroB lowB5 highB5 ((mapsB 5 (by omega)).trans valueA5)
  have inverseB5 := c01ZeroReturnTen[ng_old_inverse] (columnSum b B 5) 0 0 (2+5*r)
    (DecimalDigits.carry (columnSum b B) 6)
    (DecimalDigits.carry (columnSum b B) (B-6)) cellB5
    (by omega) (by omega) (by omega) (by decide)
  have valueB5 : columnSum b B 5=1+2*r := by
    rcases (show r=0 ∨ r=1 by omega) with h | h
    · simpa only [h] using inverseB5.1
    · simpa only [h] using inverseB5.1

  obtain ⟨c,C,stepC,_smallC⟩ :=
    c01ZeroReturn[actual_pzero_one_T_step] ((t-1)-1) B b (by omega) canB wordB
  obtain ⟨canC,widthC,_nextC,mapsC,zeroC,_currentC,wordC,_noC⟩ := stepC
  have roomC : 6≤C := by omega
  have adC := canonical_admissible _ _ _ canC
  have fourthC : columnSum c C 3=11 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) wordC
  have lowC := c01ZeroReturn[four_prefix_carry_values] (columnSum c C) 1 5 10 11 wordC
  have lowC3 : DecimalDigits.carry (columnSum c C) 3=1 := lowC.1
  have lowC4 : DecimalDigits.carry (columnSum c C) 4=1 := lowC.2
  have highC4 : DecimalDigits.carry (columnSum c C) (C-4)=1 :=
    c01ZeroReturn[reverse_four_from_fixed_column] (columnSum c C) C 11 1 4 1
      adC (by omega) zeroC fourthC lowC3 ((mapsC 3 (by omega)).trans fourthB)
      (by intro z hz he; simp only [SevenColumn.lowDigit] at he; omega)
  have cellC4 := c01ZeroReturnTen[ng_cell] (columnSum c C) C 4 1 1 5
    adC (by omega) zeroC lowC4 highC4 ((mapsC 4 (by omega)).trans valueB4)
  have inverseC4 := c01ZeroReturnTen[ng_old_inverse] (columnSum c C 4) 1 1 5
    (DecimalDigits.carry (columnSum c C) 5)
    (DecimalDigits.carry (columnSum c C) (C-5)) cellC4
    (by decide) (by decide) (by decide) (by decide)
  have valueC4 : columnSum c C 4=12 := inverseC4.1
  have highC5 : DecimalDigits.carry (columnSum c C) (C-5)=0 := inverseC4.2.1
  have lowC5 : DecimalDigits.carry (columnSum c C) 5=1 := inverseC4.2.2
  have cellC5 := c01ZeroReturnTen[ng_cell] (columnSum c C) C 5 1 0 (1+2*r)
    adC (by omega) zeroC lowC5 highC5 ((mapsC 5 (by omega)).trans valueB5)
  have inverseC5 := c01ZeroReturnTen[ng_old_inverse] (columnSum c C 5) 1 0 (1+2*r)
    (DecimalDigits.carry (columnSum c C) 6)
    (DecimalDigits.carry (columnSum c C) (C-6)) cellC5
    (by omega) (by omega) (by omega) (by decide)
  have valueC5 : columnSum c C 5=r := by
    rcases (show r=0 ∨ r=1 by omega) with h | h
    · simpa only [h] using inverseC5.1
    · simpa only [h] using inverseC5.1
  have full := congrArg (fun xs : List Nat => xs++[columnSum c C 4,columnSum c C 5]) wordC
  change wordPrefix (columnSum c C) 6=[1,5,10,11,columnSum c C 4,columnSum c C 5] at full
  rw [valueC4,valueC5] at full
  exact actual_one_five_ten_eleven_twelve_small_impossible
    (((t-1)-1)-1) C r c roomC hr canC full

end P196.Actual196NongrowthAdjacency.TenFourSixSeventeenZeroTailExclusion

#print axioms P196.Actual196NongrowthAdjacency.TenFourSixSeventeenZeroTailExclusion.actual_ten_four_six_seventeen_zero_tail_impossible
