import Lean.PrivateName
import P196.Actual196TwoFourteenOuterLastRows
import P196.Actual196FourteenSourceNineReturnSlice05
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-! SOURCE_ONLY_UNCOMPILED.
The retained second neutral branch is excluded by the original plus-nine,
interior and equal-balance contracts. Their terminal reverse premises stay
attached to the same OverflowTail; no inverse evaluator is used.
-/
namespace P196.Actual196NongrowthAdjacency.OneTenSixteenSevenSeventeenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "neutralCutLast[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenOuterLastRows
  let owner := `Actual196TwoFourteenOuterAncestry
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "neutralCutPrefix[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let owner := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem growing_tail_impossible
    (s : List Nat) (tail : OverflowTail [10,16,7,17] s 10 1 1) : False := by
  obtain ⟨A,z,_sA,_listA,Abound,zbit,reverseA,emissionA,tailA⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨B,y,_sB,_listB,Bbound,ybit,reverseB,emissionB,tailB⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tailA
  obtain ⟨valueA,lowerA,terminalA⟩ :=
    neutralCutLast[growing_plus_nine_balance] 1 1 A z y
      (by decide) Abound zbit ybit reverseA emissionA reverseB
  have zOne : z=1 := by
    by_cases zero : z=0
    · have impossible := (terminalA zero).1
      omega
    · omega
  have valueAEighteen : A=18 := by omega
  rw [lowerA,zOne,valueAEighteen] at emissionB
  rw [valueAEighteen,zOne] at reverseB
  rw [lowerA,zOne] at tailB
  obtain ⟨C,w,_sC,_listC,Cbound,wbit,reverseC,emissionC,tailC⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tailB
  obtain ⟨valueB,lowerB⟩ := growing_source_balance 9 7 1 B y w
    (by decide) (by decide) (by decide) Bbound ybit wbit
    reverseB emissionB reverseC
  rw [lowerB] at emissionC tailC
  rw [valueB] at reverseC emissionC
  obtain ⟨D,k,_sD,_listD,_Dbound,kbit,reverseD,emissionD,_terminalD⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tailC
  obtain ⟨valueC,lowerC,_wOrder⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_equal_balance
      7 y C w k ybit Cbound wbit kbit reverseC emissionC reverseD
  rw [lowerC] at emissionD
  rw [valueC] at reverseD emissionD
  have bound := growing_output_bounds 0 w 17 D k wbit kbit
    (by simpa only [Nat.zero_add] using reverseD)
    (by simpa only [Nat.zero_add] using emissionD)
  omega

theorem actual_one_ten_sixteen_seven_seventeen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,10,16,7,17]) : False := by
  have wide : 6≤W := by
    apply Classical.byContradiction
    intro small
    have five : W=5 := by omega
    subst W
    have first : columnSum d 5 0=1 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) word
    have fifth : columnSum d 5 4=17 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) word
    have symmetry := DecimalDigits.columnSum_symmetric d 5 0 (by decide)
    change columnSum d 5 0=columnSum d 5 4 at symmetry
    omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  have first : columnSum d W 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  obtain ⟨e,K,canE,width,columns,mode⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t W d positive (by omega) can first
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at width
  change DecimalDigits.carry q K=1 at mode
  have nonzero : DecimalDigits.carry q K≠0 := by
    rw [mode]
    decide
  have same : K+1=W :=
    (show nextWidth q K=K+1 from if_neg nonzero).symm.trans width
  have image := (neutralCutPrefix[prefix_congr]
    (nextColumns q K) (columnSum d W) W 5 room columns).trans word
  have frame := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
    1 [10,16,7,17] q K ad (by change 5≤K; omega) mode image
  have tail := frame.2
  change OverflowTail [10,16,7,17] (segment q 1 4) 10 1 1 at tail
  exact growing_tail_impossible _ tail

#print axioms actual_one_ten_sixteen_seven_seventeen_impossible
end P196.Actual196NongrowthAdjacency.OneTenSixteenSevenSeventeenExclusion
