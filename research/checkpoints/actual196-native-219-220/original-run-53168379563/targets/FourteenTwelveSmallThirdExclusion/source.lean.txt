import P196.Actual196NongrowthAdjacency.SevenSixSmallThirdExclusion
import P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory

/-! SOURCE_ONLY_UNCOMPILED.
A direct all-C actual attachment to the separately owned shared
seven/six/small-third exclusion. The shared endpoint and its original
three/thirteen supplier are reused, not proved again here.
-/
namespace P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.SevenSixSmallThirdExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fourteen_twelve_small_nongrowing_source
    (C : Nat) (small : C≤17) (s : List Nat)
    (history : NoOverflow [14,12,C] s 0 0) :
    ∃ a, a≤8 ∧ s=[7,6,a] := by
  obtain ⟨a0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have a0Value : a0=7 := value0
  have z0Value : z0=0 := port0
  rw [lower0,z0Value] at tail0
  obtain ⟨a1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ := nongrowing_inverse_unique 12 a1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emit1
  have a1Value : a1=6 := value1
  have z1Value : z1=0 := port1
  rw [lower1,z1Value] at tail1
  obtain ⟨a,z,s3,list2,_bound2,_bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  have sumTen : a+z<10 := by
    simp only [SevenColumn.carry] at reverse2
    omega
  have aTen : a<10 := by omega
  have emitted : C=a+(a+z) := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt aTen,Nat.mod_eq_of_lt sumTen] using emit2
  have smallA : a≤8 := by omega
  cases tail2
  refine ⟨a,smallA,?_⟩
  rw [list0,list1,list2,a0Value,a1Value]

theorem actual_fourteen_twelve_small_third_impossible
    (t W C : Nat) (d : Nat → Nat) (room : 5≤W) (small : C≤17)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[14,12,C]) : False := by
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at widthE
  have image : wordPrefix (nextColumns q K) 3=[14,12,C] := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2]=[14,12,C]
    change [columnSum d W 0,columnSum d W 1,columnSum d W 2]=[14,12,C] at word
    rw [columnsE 0 (by omega),columnsE 1 (by omega),columnsE 2 (by omega)]
    exact word
  have head : nextColumns q K 0=14 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have zero := forward_head_gt_ten_nongrowing q K ad (by omega)
  have same : K=W := by simpa [nextWidth,zero] using widthE
  have history := nongrowing_prefix q K 3 [14,12,C] ad (by omega) zero image
  obtain ⟨a,smallA,sourceWord⟩ :=
    fourteen_twelve_small_nongrowing_source C small _ history
  exact actual_seven_six_small_third_impossible
    (t-1) K a e (by omega) smallA canE sourceWord

theorem actual_fourteen_selected_three_first_bit
    (t W p : Nat) (d : Nat → Nat) (room : 5≤W) (pBit : p<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[14,3+9*p,3]) : p=0 := by
  by_cases zero : p=0
  · exact zero
  · have one : p=1 := by omega
    have fixedWord : wordPrefix (columnSum d W) 3=[14,12,3] := by
      simpa only [one] using word
    exact False.elim (actual_fourteen_twelve_small_third_impossible
      t W 3 d room (by decide) can fixedWord)

#print axioms actual_fourteen_twelve_small_third_impossible
#print axioms actual_fourteen_selected_three_first_bit
end P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion
