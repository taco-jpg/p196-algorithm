import P196.Actual196TwoFourteenOuterDescent
import P196.Actual196FourteenSourceNineReturnSlice05
import P196.Actual196BSecondNongrowingRootOneLowReturnObstruction
import P196.Actual196OneNineEightSevenGrowingRestriction
import P196.Direct196Overflow.ANongrowthEntry

/-! SOURCE_ONLY_UNCOMPILED.
The actual [5,8,2+4*b] obligation retains the supplied PreviousColumnRow
before selecting its mode and b. Every earlier actual row is obtained from
the original predecessor factory. The established original CP123 actual [5,8] mode endpoint and original
inverse, neutral-nine and minus-one contracts are reused. The reached
[3,13] row uses the original accepted endpoint with its strict clock derived
internally from the original first-step identity and canonical decimal length.
No scalar inverse or original actual mode/exclusion derivation is copied.
Both bits in the surviving [14,3+9*p,3+9*q] source remain free, and its full
OverflowTail retains the final adjacent reverse-carry witness. -/
namespace P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem previous_nongrowing_three
    (t W A B C : Nat) (d : Nat → Nat) (room : 4≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[A,B,C])
    (select : ∀ (q : Nat → Nat) (K : Nat), Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[A,B,C] → DecimalDigits.carry q K=0) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
      NoOverflow [A,B,C] (wordPrefix (columnSum e K) 3) 0 0 := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d room can
  obtain ⟨e,K,canE,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at width
  have maximum : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have fit : 3≤K := by omega
  have image : wordPrefix (nextColumns q K) 3=[A,B,C] :=
    (Actual196FourteenSourceEighteenZeroReturn.image_three
      q K W d (by omega) columns).trans word
  have mode := select q K ad fit image
  have same : K=W :=
    (show nextWidth q K=K from if_pos mode).symm.trans width
  exact ⟨e,K,⟨canE,width,columns,mode⟩,same,
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [A,B,C] ad fit mode image⟩







private theorem seven_six_four_nongrowing
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 3≤K)
    (word : wordPrefix (nextColumns q K) 3=[7,6,4]) :
    DecimalDigits.carry q K=0 := by
  by_cases zero : DecimalDigits.carry q K=0
  · exact zero
  · have bounded := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have mode : DecimalDigits.carry q K=1 := by omega
    have frame := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      7 [6,4] q K ad (by change 3≤K; exact room) mode word
    have tail : OverflowTail [6,4] (segment q 1 2) 16 1 1 := frame.2
    obtain ⟨A,z,_sA,_wordA,hA,hz,reverseA,second,tailA⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
    obtain ⟨_one,zZero,valueA,lowerA⟩ :=
      Actual196BSecondNongrowingRootOneLowReturnObstruction.growing_minus_one_balance
        7 1 A z (by decide) (by decide) hA hz reverseA second
    rw [lowerA,valueA,zZero] at tailA
    obtain ⟨B,r,_sB,_wordB,_hB,hr,reverseB,third,_tailB⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tailA
    have rZero : r=0 := by
      simp only [SevenColumn.carry] at reverseB
      omega
    rw [rZero] at third
    change 4=lowDigit B 1+9 at third
    omega







private theorem fourteen_twelve_nine_source
    (s : List Nat)
    (history : NoOverflow [14,12,9] s 0 0) : s=[7,6,4] := by
  obtain ⟨A,p,_sA,wordA,hA,hp,reverseA,first,tailA⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons history
  have invA :=
    Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      14 A 0 0 p (by decide) (by decide) (by decide)
      hA (by decide) hp reverseA first
  have valueA : A=7 := invA.1
  have pValue : p=0 := invA.2.1
  have lowerA : SevenColumn.carry A 0=0 := invA.2.2
  rw [lowerA,pValue] at tailA
  obtain ⟨B,q,_sB,wordB,hB,hq,reverseB,second,tailB⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tailA
  have invB :=
    Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      12 B 0 0 q (by decide) (by decide) (by decide)
      hB (by decide) hq reverseB second
  have valueB : B=6 := invB.1
  have qValue : q=0 := invB.2.1
  have lowerB : SevenColumn.carry B 0=0 := invB.2.2
  rw [lowerB,qValue] at tailB
  obtain ⟨C,r,_sC,wordC,hC,hr,reverseC,third,tailC⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tailB
  have valueC : C=4 :=
    (Actual196BSecondNongrowingRootOneNongrowingUniqueness.nine_zero_ports
      C r hC hr reverseC third).1
  cases tailC
  rw [wordA,wordB,wordC,valueA,valueB,valueC] <;> rfl

private theorem seven_six_four_source
    (s : List Nat)
    (history : NoOverflow [7,6,4] s 0 0) : s=[3,13,1] := by
  obtain ⟨A,p,_sA,wordA,hA,hp,reverseA,first,tailA⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons history
  have invA :=
    Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      7 A 0 0 p (by decide) (by decide) (by decide)
      hA (by decide) hp reverseA first
  have valueA : A=3 := invA.1
  have pValue : p=1 := invA.2.1
  have lowerA : SevenColumn.carry A 0=0 := invA.2.2
  rw [lowerA,pValue] at tailA
  obtain ⟨B,q,_sB,wordB,hB,hq,reverseB,second,tailB⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tailA
  have invB :=
    Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      6 B 0 1 q (by decide) (by decide) (by decide)
      hB (by decide) hq reverseB second
  have valueB : B=13 := invB.1
  have qValue : q=0 := invB.2.1
  have lowerB : SevenColumn.carry B 0=1 := invB.2.2
  rw [lowerB,qValue] at tailB
  obtain ⟨C,r,_sC,wordC,hC,hr,reverseC,third,tailC⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tailB
  have valueC : C=1 :=
    (Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      4 C 1 0 r (by decide) (by decide) (by decide)
      hC (by decide) hr reverseC third).1
  cases tailC
  rw [wordA,wordB,wordC,valueA,valueB,valueC] <;> rfl





private theorem actual_fourteen_twelve_nine_impossible
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[14,12,9]) : False := by
  have wide : 4≤W := by
    apply Classical.byContradiction
    intro narrow
    have three : W=3 := by omega
    have first : columnSum d W 0=14 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) word
    have third : columnSum d W 2=9 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) word
    have reflected := DecimalDigits.columnSum_symmetric d W 0 (by omega)
    rw [show W-1-0=2 by omega,first,third] at reflected
    omega
  obtain ⟨e,K,previousE,sameE,localE⟩ :=
    previous_nongrowing_three t W 14 12 9 d wide can word (by
      intro q K ad _fit image
      have first : nextColumns q K 0=14 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) image
      exact Actual196FourteenSourceEighteenZeroReturn.forward_head_gt_ten_nongrowing
        q K ad (by omega))
  have sourceE := fourteen_twelve_nine_source _ localE
  obtain ⟨f,J,previousF,sameF,localF⟩ :=
    previous_nongrowing_three (t-1) K 7 6 4 e (by omega)
      previousE.1 sourceE seven_six_four_nongrowing
  have sourceF := seven_six_four_source _ localF
  have strictF : 1<(t-1)-1 := by
    have positiveF := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
      ((t-1)-1) J f (by omega) previousF.1
    apply Classical.byContradiction
    intro short
    have clockOne : (t-1)-1=1 := by omega
    have lengthF := DecimalQuantitativeMass.decimalLength_of_canonical
      _ _ _ previousF.1
    rw [clockOne,Lychrel196.first_steps.1] at lengthF
    have initialLength : DecimalQuantitativeMass.decimalLength 887=3 := by
      simp [DecimalQuantitativeMass.decimalLength]
    rw [initialLength] at lengthF
    omega
  have firstF : columnSum f J 0=3 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) sourceF
  have secondF : columnSum f J 1=13 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) sourceF
  exact Direct196Overflow.ANongrowthEntry.actual_three_thirteen_impossible
    ((t-1)-1) J f strictF (by omega) previousF.1 firstF secondF

private theorem growing_two_source
    (s : List Nat) (history : OverflowTail [8,2] s 14 1 1) :
    s=[12,9] := by
  obtain ⟨A,p,_sA,wordA,hA,hp,reverseA,second,tailA⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons history
  obtain ⟨n,hn,nextReverseA⟩ := tailA.outer_carry
  obtain ⟨valueA,lowerA⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 3 1 A p n (by decide) (by decide) (by decide)
      hA hp hn reverseA second nextReverseA
  rw [lowerA,valueA] at tailA
  obtain ⟨B,q,_sB,wordB,hB,hq,reverseB,third,tailB⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tailA
  obtain ⟨pOne,_qZero,valueB,_lowerB⟩ :=
    Actual196BSecondNongrowingRootOneLowReturnObstruction.growing_minus_one_balance
      3 p B q (by decide) hp hB hq reverseB third
  cases tailB
  rw [wordA,wordB,valueA,pOne,valueB] <;> rfl

private theorem growing_six_source
    (s : List Nat) (history : OverflowTail [8,6] s 14 1 1) :
    ∃ p q, p<2 ∧ q<2 ∧ s=[3+9*p,3+9*q] := by
  obtain ⟨A,p,_sA,wordA,hA,hp,reverseA,second,tailA⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons history
  obtain ⟨n,hn,nextReverseA⟩ := tailA.outer_carry
  obtain ⟨valueA,lowerA⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 3 1 A p n (by decide) (by decide) (by decide)
      hA hp hn reverseA second nextReverseA
  rw [lowerA,valueA] at tailA
  obtain ⟨B,q,_sB,wordB,hB,hq,reverseB,third,tailB⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tailA
  obtain ⟨r,hr,nextReverseB⟩ := tailB.outer_carry
  obtain ⟨valueB,_lowerB⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      3 3 p B q r (by decide) (by decide) hp
      hB hq hr reverseB third nextReverseB
  cases tailB
  refine ⟨p,q,hp,hq,?_⟩
  rw [wordA,wordB,valueA,valueB] <;> rfl

private theorem five_eight_room
    (W b : Nat) (d : Nat → Nat) (_bbit : b<2) (room : 3≤W)
    (word : wordPrefix (columnSum d W) 3=[5,8,2+4*b]) : 4≤W := by
  apply Classical.byContradiction
  intro narrow
  have three : W=3 := by omega
  have first : columnSum d W 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have third : columnSum d W 2=2+4*b :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  have reflected := DecimalDigits.columnSum_symmetric d W 0 (by omega)
  rw [show W-1-0=2 by omega,first,third] at reflected
  omega

def SelectedGrowingHistory
    (t W b mode : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  PreviousColumnRow t W d e K mode ∧ mode=1 ∧ b=1 ∧
    K+1=W ∧ 4≤W ∧ 3≤K ∧
    ∃ p q, p<2 ∧ q<2 ∧
      wordPrefix (columnSum e K) 3=[14,3+9*p,3+9*q] ∧
      OverflowTail [8,6] (segment (columnSum e K) 1 2) 14 1 1

theorem refine_supplied_five_eight_small_third_history
    (t W b mode : Nat) (d e : Nat → Nat) (K : Nat)
    (bbit : b<2) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[5,8,2+4*b])
    (previous : PreviousColumnRow t W d e K mode) :
    SelectedGrowingHistory t W b mode d e K := by
  have retained := previous
  obtain ⟨canE,width,columns,modeE⟩ := previous
  have wide := five_eight_room W b d bbit room word
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at width
  change DecimalDigits.carry q K=mode at modeE
  have maximum : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have fit : 3≤K := by omega
  have image : wordPrefix (nextColumns q K) 3=[5,8,2+4*b] :=
    (Actual196FourteenSourceEighteenZeroReturn.image_three
      q K W d room columns).trans word
  have headTwo : wordPrefix (columnSum d W) 2=[5,8] := by
    have first : columnSum d W 0=5 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) word
    have second : columnSum d W 1=8 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) word
    change [columnSum d W 0,columnSum d W 1]=[5,8]
    rw [first,second]
  obtain ⟨other,J,canOther,_fitOther,_strictOther,grownOther,
      _widthOther,_columnsOther,_modeOther⟩ :=
    Actual196OneNineEightSevenGrowingRestriction.actual_five_eight_growing_predecessor
      t W d wide can headTwo
  have sameWidth : K=J :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ canE).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ canOther)
  have notZero : DecimalDigits.carry q K≠0 := by
    intro zero
    have same : K=W :=
      (show nextWidth q K=K from if_pos zero).symm.trans width
    omega
  have bounded := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
  have growing : DecimalDigits.carry q K=1 := by omega
  have one : mode=1 := by omega
  have grown : K+1=W := by simpa [nextWidth,growing] using width
  have bOne : b=1 := by
    by_cases selected : b=1
    · exact selected
    · have bZero : b=0 := by omega
      have zeroImage : wordPrefix (nextColumns q K) 3=[5,8,2] := by
        simpa only [bZero] using image
      have frame := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
        5 [8,2] q K ad (by change 3≤K; exact fit) growing zeroImage
      have headQ : q 0=14 := frame.1
      have tail : OverflowTail [8,2] (segment q 1 2) 14 1 1 := frame.2
      have sourceTail := growing_two_source _ tail
      have source : wordPrefix q 3=[14,12,9] := by
        change [q 1,q 2]=[12,9] at sourceTail
        change [q 0,q 1,q 2]=[14,12,9]
        rw [headQ]
        exact congrArg (List.cons 14) sourceTail
      exact False.elim
        (actual_fourteen_twelve_nine_impossible (t-1) K e fit canE source)
  have selectedImage : wordPrefix (nextColumns q K) 3=[5,8,6] := by
    simpa only [bOne] using image
  have frame := Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
    5 [8,6] q K ad (by change 3≤K; exact fit) growing selectedImage
  have headQ : q 0=14 := frame.1
  have tail : OverflowTail [8,6] (segment q 1 2) 14 1 1 := frame.2
  obtain ⟨p,r,pbit,rbit,sourceTail⟩ := growing_six_source _ tail
  have source : wordPrefix q 3=[14,3+9*p,3+9*r] := by
    change [q 1,q 2]=[3+9*p,3+9*r] at sourceTail
    change [q 0,q 1,q 2]=[14,3+9*p,3+9*r]
    rw [headQ]
    exact congrArg (List.cons 14) sourceTail
  exact ⟨retained,one,bOne,grown,wide,fit,p,r,pbit,rbit,source,tail⟩

theorem actual_five_eight_small_third_growing_history
    (t W b : Nat) (d : Nat → Nat) (bbit : b<2) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[5,8,2+4*b]) :
    ∃ e K, SelectedGrowingHistory t W b 1 d e K := by
  have wide := five_eight_room W b d bbit room word
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d wide can
  obtain ⟨e,K,canE,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have previous : PreviousColumnRow t W d e K
      (DecimalDigits.carry (columnSum e K) K) :=
    ⟨canE,width,columns,rfl⟩
  have selected := refine_supplied_five_eight_small_third_history t W b
    (DecimalDigits.carry (columnSum e K) K) d e K bbit room can word previous
  have one := selected.2.1
  rw [one] at selected
  exact ⟨e,K,selected⟩

#print axioms refine_supplied_five_eight_small_third_history
#print axioms actual_five_eight_small_third_growing_history
end P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory
