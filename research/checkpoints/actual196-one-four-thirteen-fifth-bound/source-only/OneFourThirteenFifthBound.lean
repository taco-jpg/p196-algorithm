import P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion

/-! SOURCE_ONLY_UNCOMPILED.
Generalize the accepted210 terminal calculation to an arbitrary fifth output.
The original three-column scalar contracts 和 NEXT reverse joins are reused.
This is an actual-prefix bound, not a first-hit coverage assertion.
-/
namespace P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem one_four_thirteen_fifth_bound
    (j C : Nat) (jBit : j<2) (s : List Nat)
    (history : OverflowTail [4,13,j,C] s 10 1 1) : C≤10+j := by
  obtain ⟨x,p,s1,word1,xBound,pBit,reverse1,emitted1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨next1,next1Bit,nextReverse1⟩ := tail1.outer_carry
  obtain ⟨xValue,lower1⟩ := growing_source_balance 1 3 1 x p next1
    (by decide) (by decide) (by decide) xBound pBit next1Bit
    reverse1 emitted1 nextReverse1
  rw [lower1,xValue] at tail1
  obtain ⟨y,q,s2,word2,yBound,qBit,reverse2,emitted2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  obtain ⟨pZero,qOne,yNine,_lower2⟩ :=
    smallFourthOriginal[growing_top_output_ports] 3 p y q
      (by decide) (by decide) pBit yBound qBit reverse2 emitted2
  rw [pZero,yNine,qOne] at tail2
  obtain ⟨z,r,s3,word3,zBound,rBit,reverse3,emitted3,tail3⟩ :=
    fourThirteenOld[overflow_uncons] tail2
  have rOne : r=1 := by
    simp only [SevenColumn.carry] at reverse3
    omega
  obtain ⟨next3,next3Bit,nextReverse3⟩ := tail3.outer_carry
  have thirdEmission := emitted3
  have thirdReverse := nextReverse3
  rw [rOne] at thirdEmission thirdReverse
  have zValue : z=10+j := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at thirdEmission thirdReverse
    omega
  have lower3 : SevenColumn.carry z (SevenColumn.carry 9 0)=1 := by
    rw [zValue]
    simp only [SevenColumn.carry]
    omega
  rw [lower3,zValue,rOne] at tail3
  obtain ⟨last,rLast,s4,word4,lastBound,rLastBit,reverse4,emitted4,tail4⟩ :=
    fourThirteenOld[overflow_uncons] tail3
  rcases (show j=0 ∨ j=1 by omega) with hj | hj <;>
    rcases (show rLast=0 ∨ rLast=1 by omega) with hr | hr <;>
    rw [hj,hr] at emitted4 <;>
    simp only [SevenColumn.lowDigit] at emitted4 <;>
    omega

theorem actual_one_four_thirteen_fifth_bound
    (t L j C : Nat) (d : Nat → Nat) (jBit : j<2) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,4,13,j,C]) : C≤10+j := by
  apply Classical.byContradiction
  intro violation
  have six : 6≤L := by
    apply Classical.byContradiction
    intro narrow
    have first : columnSum d L 0=1 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) word
    have last : columnSum d L 4=C :=
      congrArg (fun xs : List Nat => xs.getD 4 0) word
    have reflected := DecimalDigits.columnSum_symmetric d L 0 (by omega)
    have index : L-1-0=4 := by omega
    rw [index] at reflected
    omega
  have positive := actual_width_four_positive t L d (by omega) can
  have head : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  obtain ⟨e,K,canE,widthE,columnsE,oneE⟩ :=
    actual_head_one_growing_predecessor t L d positive (by omega) can head
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=L at widthE
  change DecimalDigits.carry q K=1 at oneE
  have width : K+1=L := by simpa [nextWidth,oneE] using widthE
  have image := (fourThirteenOld[image_five] q K L d room columnsE).trans word
  have frame := fourThirteenOld[growing_five_frame]
    1 4 13 j C (by decide) (by decide) q K ad (by omega) oneE image
  exact violation (one_four_thirteen_fifth_bound j C jBit _ frame.2)

#print axioms one_four_thirteen_fifth_bound
#print axioms actual_one_four_thirteen_fifth_bound
end P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound
