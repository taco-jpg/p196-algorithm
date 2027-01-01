import P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
import P196.Actual196FourteenSourceNineReturnSlice05
import P196.Actual196BSecondNongrowingRootOneLowFifthFirstPort

/-! SOURCE_ONLY_NATIVE_PENDING.
The new fifth7 boundary of the third-growing branch. Original interior and
equal-balance contracts preserve every adjacent reverse witness. The actual
attachment retains the supplied predecessor e/K and its whole map, then
selects only its earlier nongrowing row. No original scalar proof is copied.
-/
namespace P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem growing_seven_source
    (s : List Nat) (history : OverflowTail [10,14,13,7] s 11 1 1) :
    ∃ p v w u, p<2 ∧ v<2 ∧ w<2 ∧ u<2 ∧ u≤w ∧
      s=[8+9*p,6+9*v,7+9*w,9*u] := by
  obtain ⟨a,p,_s1,word1,ha,hp,hy1,hv1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨n1,hn1,reverse1⟩ := tail1.outer_carry
  obtain ⟨eq1,lower1⟩ := growing_source_balance 2 8 1 a p n1
    (by decide) (by decide) (by decide) ha hp hn1 hy1 hv1 reverse1
  rw [lower1,eq1] at tail1
  obtain ⟨b,v,_s2,word2,hb,hv,hy2,hv2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  obtain ⟨n2,hn2,reverse2⟩ := tail2.outer_carry
  obtain ⟨eq2,lower2⟩ := growing_source_balance 8 6 p b v n2
    (by decide) (by decide) hp hb hv hn2 hy2 hv2 reverse2
  rw [lower2,eq2] at tail2
  obtain ⟨c,w,_s3,word3,hc,hw,hy3,hv3,tail3⟩ :=
    fourThirteenOld[overflow_uncons] tail2
  obtain ⟨n3,hn3,reverse3⟩ := tail3.outer_carry
  obtain ⟨eq3,lower3⟩ := growing_source_balance 6 7 v c w n3
    (by decide) (by decide) hv hc hw hn3 hy3 hv3 reverse3
  rw [lower3,eq3] at tail3
  obtain ⟨d,u,_s4,word4,hd,hu,hy4,hv4,tail4⟩ :=
    fourThirteenOld[overflow_uncons] tail3
  obtain ⟨n4,hn4,reverse4⟩ := tail4.outer_carry
  obtain ⟨eq4,_lower4,order⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_equal_balance
      7 w d u n4 hw hd hu hn4 hy4 hv4 reverse4
  cases tail4
  refine ⟨p,v,w,u,hp,hv,hw,hu,order,?_⟩
  rw [word1,word2,word3,word4,eq1,eq2,eq3,eq4]

def GrowingSevenHistory
    (t L : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 6≤L ∧
  wordPrefix (columnSum d L) 5=[2,10,14,13,7] ∧
  PreviousColumnRow t L d e K 1 ∧ K+1=L ∧ 6≤K ∧
  OverflowTail [10,14,13,7] (segment (columnSum e K) 1 4) 11 1 1 ∧
  ∃ v w u, v<2 ∧ w<2 ∧ u<2 ∧ u≤w ∧
    wordPrefix (columnSum e K) 5=[11,8,6+9*v,7+9*w,9*u] ∧
    ∃ f H, PreviousColumnRow (t-1) K e f H 0 ∧ H=K

theorem refine_supplied_growing_seven_history
    (t L : Nat) (d e : Nat → Nat) (K : Nat)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[2,10,14,13,7])
    (previous : PreviousColumnRow t L d e K 1) :
    GrowingSevenHistory t L d e K := by
  have retained := previous
  obtain ⟨canE,widthE,columnsE,one⟩ := previous
  let q := columnSum e K
  have adE : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=L at widthE
  change DecimalDigits.carry q K=1 at one
  have width : K+1=L := by simpa [nextWidth,one] using widthE
  have roomE : 5≤K := by omega
  have image := (fourThirteenOld[image_five] q K L d
    (by omega) columnsE).trans word
  obtain ⟨headE,tail⟩ := fourThirteenOld[growing_five_frame]
    2 10 14 13 7 (by decide) (by decide) q K adE roomE one image
  obtain ⟨p,v,w,u,pbit,vbit,wbit,ubit,order,sourceTail⟩ :=
    growing_seven_source _ tail
  have source : wordPrefix q 5=[11,8+9*p,6+9*v,7+9*w,9*u] := by
    change [q 1,q 2,q 3,q 4]=[8+9*p,6+9*v,7+9*w,9*u] at sourceTail
    change [q 0,q 1,q 2,q 3,q 4]=[11,8+9*p,6+9*v,7+9*w,9*u]
    rw [headE]
    exact congrArg (List.cons 11) sourceTail
  have positiveE := actual_width_four_positive (t-1) K e (by omega) canE
  obtain ⟨f,H,canF,widthF,columnsF⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      (t-1) K e positiveE canE
  let qf := columnSum f H
  have adF : Admissible H qf := canonical_admissible _ _ _ canF
  have first : columnSum e K 0=11 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) source
  have emitFirst : nextColumns qf H 0=11 :=
    (columnsF 0 (by omega)).trans first
  have zero := forward_head_gt_ten_nongrowing qf H adF (by omega)
  change nextWidth qf H=K at widthF
  have same : H=K :=
    (show nextWidth qf H=H from if_pos zero).symm.trans widthF
  have positiveF := actual_width_four_positive ((t-1)-1) H f (by omega) canF
  have pzero : p=0 := by
    by_cases isZero : p=0
    · exact isZero
    · have pOne : p=1 := by omega
      have second : columnSum e K 1=8+9*p :=
        congrArg (fun xs : List Nat => xs.getD 1 0) source
      have emitSecond : nextColumns qf H 1=17 := by
        rw [columnsF 1 (by omega),second,pOne]
      exact False.elim
        (Actual196BSecondNongrowingRootOneLowFifthFirstPort.actual_nongrowing_image_eleven_seventeen_impossible
          ((t-1)-1) H f positiveF (by omega) canF zero emitFirst emitSecond)
  have selected : wordPrefix (columnSum e K) 5=[11,8,6+9*v,7+9*w,9*u] := by
    simpa only [pzero,Nat.mul_zero,Nat.add_zero] using source
  have wide : 6≤K := by
    apply Classical.byContradiction
    intro narrow
    have five : K=5 := by omega
    have fifth : columnSum e K 4=9*u :=
      congrArg (fun xs : List Nat => xs.getD 4 0) selected
    have reflected := DecimalDigits.columnSum_symmetric e K 0 (by omega)
    have lastIndex : K-1-0=4 := by omega
    rw [lastIndex] at reflected
    omega
  exact ⟨can,room,word,retained,width,wide,tail,v,w,u,
    vbit,wbit,ubit,order,selected,f,H,⟨canF,widthF,columnsF,zero⟩,same⟩

#print axioms growing_seven_source
#print axioms refine_supplied_growing_seven_history
end P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory
