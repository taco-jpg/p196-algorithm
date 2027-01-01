import Lean.PrivateName
import P196.Actual196OneNineEightSevenGrowingRestriction
import P196.Direct196Overflow.ANongrowthEntry
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196BSecondNongrowingRootOneLowReturnObstruction
import P196.Actual196FourteenSourceNineReturnSlice05

/-! SOURCE_ONLY_UNCOMPILED.
A shared actual [7,6,C] obstruction for C<=8 at own width at least five.
The original CP123 predecessor factory and ANongrowthEntry [3,13] theorem
are reused. The growing arm retains the NEXT reverse at source9.
This is a checkpoint of the [11,15,5,...] survivor work, not its completion.
-/
namespace P196.Actual196NongrowthAdjacency.SevenSixSmallThirdExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196BSecondNongrowingRootOneLowReturnObstruction
  (growing_minus_one_balance)
open Actual196FourteenSourceNineReturnSlice (growing_prefix_frame)
open Actual196FourteenSourceEighteenZeroReturn (overflow_uncons)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sevenSixCell[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let owner := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "sevenSixOld[" n:ident "]" : term => do
  let supplier := `P196.Actual196OneNineEightSevenGrowingRestriction
  let owner := `Actual196OneNineEightSevenGrowingRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem seven_six_small_growing_false
    (C : Nat) (s : List Nat) (small : C≤8)
    (history : OverflowTail [6,C] s 16 1 1) : False := by
  obtain ⟨A,p,_sA,_eqA,hA,hp,reverseA,second,tailA⟩ :=
    overflow_uncons history
  obtain ⟨B,q,_sB,_eqB,_hB,hq,reverseB,third,_tailB⟩ :=
    overflow_uncons tailA
  obtain ⟨_one,pZero,valueA,lowA⟩ := growing_minus_one_balance
    7 1 A p (by decide) (by decide) hA hp reverseA second
  rw [valueA,pZero] at reverseB
  have qZero : q=0 := by
    simp only [SevenColumn.carry] at reverseB
    omega
  rw [lowA,valueA,qZero] at third
  change C=(B+1)%10+9 at third
  omega

theorem actual_seven_six_small_third_impossible
    (t W C : Nat) (d : Nat → Nat)
    (room : 5≤W) (small : C≤8)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[7,6,C]) : False := by
  obtain ⟨e,K,canE,roomE,_clock,widthE,_columns,projection⟩ :=
    sevenSixOld[actual_previous_3_prefix] t W d (by omega) can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  have image : wordPrefix (nextColumns q K) 3=[7,6,C] :=
    projection.trans word
  by_cases mode : DecimalDigits.carry q K=0
  · have sameWidth : K=W := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=W at widthE
      rw [if_pos mode] at widthE
      exact widthE
    have out0 : nextColumns q K 0=7 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    have out1 : nextColumns q K 1=6 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) image
    have cell0 := sevenSixCell[ng_cell] q K 0 0 0 7 ad
      (by omega) mode rfl (by simpa only [Nat.sub_zero] using mode) out0
    obtain ⟨value0,high1,low1⟩ := sevenSixCell[ng_old_inverse]
      (q 0) 0 0 7 (DecimalDigits.carry q 1) (DecimalDigits.carry q (K-1))
      cell0 (by decide) (by decide) (by decide) (by decide)
    change q 0=3 at value0
    change DecimalDigits.carry q (K-1)=1 at high1
    have cell1 := sevenSixCell[ng_cell] q K 1 0 1 6 ad
      (by omega) mode low1 high1 out1
    obtain ⟨value1,_high2,_low2⟩ := sevenSixCell[ng_old_inverse]
      (q 1) 0 1 6 (DecimalDigits.carry q 2) (DecimalDigits.carry q (K-2))
      cell1 (by decide) (by decide) (by decide) (by decide)
    change q 1=13 at value1
    obtain ⟨a,N,canA,_lower,upper⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds (t-1)
    have sameNumericWidth : K=N :=
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ canE).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ canA)
    have previousClock : 1<t-1 := by omega
    exact Direct196Overflow.ANongrowthEntry.actual_three_thirteen_impossible
      (t-1) K e previousClock (by omega) canE value0 value1
  · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have grows : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 7 [6,C] q K ad
      (by change 3≤K; omega) grows image
    exact seven_six_small_growing_false C _ small frame.2

#print axioms actual_seven_six_small_third_impossible
end P196.Actual196NongrowthAdjacency.SevenSixSmallThirdExclusion
