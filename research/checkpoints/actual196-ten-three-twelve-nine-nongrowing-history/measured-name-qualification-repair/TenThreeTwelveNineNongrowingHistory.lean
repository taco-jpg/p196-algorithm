import Lean.PrivateName
import P196.Actual196TwoFourteenOuterOneZeroTenThreeSixteenHistory
import P196.Actual196NongrowthAdjacency.FiveSevenSevenSixthGrowingBounds
import P196.Actual196NongrowthAdjacency.TwelveSevenSixOneFourExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The remaining terminal [10,3,12,9,3] is refined on its supplied actual
nongrowing predecessor. The same two canonical witnesses and complete
column maps are retained. Original scalar inverses and growth bounds
are reused; the emitted-nine alternatives are not silently identified.
-/
namespace P196.Actual196NongrowthAdjacency.TenThreeTwelveNineNongrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196TwoFourteenOuterOneZero (nine_low_one_high_zero_sources)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "tenThreeCell[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let declaration := `Direct196Overflow.BTenEighteenZeroNineReturn ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

macro "tenThreePrior[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
  let declaration := supplier ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

macro "tenThreeCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TwelveSevenSixOneFourExclusion
  let declaration := supplier ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

macro "tenThreeLast[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenOuterLastRows
  let declaration := `Actual196TwoFourteenOuterAncestry ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

macro "tenThreeBound[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FiveSevenSevenSixthGrowingBounds
  let declaration := supplier ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

macro "tenThreeGap[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let declaration := `Direct196Overflow.ZeroGapASecondActual ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem first_nongrowing_source
    (s : List Nat) (history : NoOverflow [10,3,12,9,3] s 0 0) :
    ∃ a, a≤1 ∧ s=[5,1,16,4+5*a,1] := by
  obtain ⟨a0,z0,_s0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := Actual196FourteenSourceNineReturnSlice.nongrowing_uncons history
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0=5 := by simpa using heq0
  have hport0 : z0=0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1=1 := by simpa using heq1
  have hport1 : z1=1 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2=16 := by simpa using heq2
  have hport2 : z2=0 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s3,hs3,_ha3,hz3,hy3,hv3,tail3⟩ := Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail2
  obtain ⟨a,abit,h3,hport3,hlow3⟩ :=
    nine_low_one_high_zero_sources a3 z3 hz3 hy3 hv3
  rw [hport3,hlow3] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := Actual196FourteenSourceNineReturnSlice.nongrowing_uncons tail3
  obtain ⟨heq4,_port4,_low4⟩ := nongrowing_inverse_unique 3 a4 a 0 z4
    (by decide) (by decide) (by decide) ha4 abit hz4 hy4 hv4
  have h4 : a4=1 := by
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> simpa using heq4
  cases tail4
  exact ⟨a,by omega,by rw [hs0,hs1,hs2,hs3,hs4,h0,h1,h2,h3,h4]⟩

private theorem second_nongrowing_source
    (q : Nat → Nat) (K a : Nat) (abit : a≤1)
    (ad : Admissible K q) (room : 5≤K)
    (mode : DecimalDigits.carry q K=0)
    (image : wordPrefix (nextColumns q K) 5=[5,1,16,4+5*a,1]) :
    wordPrefix q 5=[2,10,17,11+3*a,10*(1-a)] := by
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
  · have y0 : nextColumns q K 0=5 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    have cell0 := tenThreeCell[ng_cell] q K 0 0 0 5
      ad (by omega) mode rfl mode y0
    have inverse0 : q 0=2 ∧ DecimalDigits.carry q (K-1)=1 ∧
        DecimalDigits.carry q 1=0 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell0
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨q0,high1,low1⟩ := inverse0
    have y1 : nextColumns q K 1=1 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) image
    have cell1 := tenThreeCell[ng_cell] q K 1 0 1 1
      ad (by omega) mode low1 high1 y1
    have inverse1 : q 1=10 ∧ DecimalDigits.carry q (K-2)=1 ∧
        DecimalDigits.carry q 2=1 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell1
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨q1,high2,low2⟩ := inverse1
    have y2 : nextColumns q K 2=16 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) image
    have cell2 := tenThreeCell[ng_cell] q K 2 1 1 16
      ad (by omega) mode low2 high2 y2
    have inverse2 : q 2=17 ∧ DecimalDigits.carry q (K-3)=1 ∧
        DecimalDigits.carry q 3=1 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell2
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨q2,high3,low3⟩ := inverse2
    have y3 : nextColumns q K 3=4 :=
      congrArg (fun xs : List Nat => xs.getD 3 0) image
    have cell3 := tenThreeCell[ng_cell] q K 3 1 1 4
      ad (by omega) mode low3 high3 y3
    have inverse3 : q 3=11 ∧ DecimalDigits.carry q (K-4)=1 ∧
        DecimalDigits.carry q 4=1 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell3
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨q3,high4,low4⟩ := inverse3
    have y4 : nextColumns q K 4=1 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) image
    have cell4 := tenThreeCell[ng_cell] q K 4 1 1 1
      ad (by omega) mode low4 high4 y4
    have inverse4 : q 4=10 ∧ DecimalDigits.carry q (K-5)=0 ∧
        DecimalDigits.carry q 5=1 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell4
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨q4,high5,low5⟩ := inverse4
    change [q 0,q 1,q 2,q 3,q 4]=[2,10,17,11,10]
    rw [q0,q1,q2,q3,q4]
  · have y0 : nextColumns q K 0=5 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    have cell0 := tenThreeCell[ng_cell] q K 0 0 0 5
      ad (by omega) mode rfl mode y0
    have inverse0 : q 0=2 ∧ DecimalDigits.carry q (K-1)=1 ∧
        DecimalDigits.carry q 1=0 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell0
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨q0,high1,low1⟩ := inverse0
    have y1 : nextColumns q K 1=1 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) image
    have cell1 := tenThreeCell[ng_cell] q K 1 0 1 1
      ad (by omega) mode low1 high1 y1
    have inverse1 : q 1=10 ∧ DecimalDigits.carry q (K-2)=1 ∧
        DecimalDigits.carry q 2=1 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell1
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨q1,high2,low2⟩ := inverse1
    have y2 : nextColumns q K 2=16 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) image
    have cell2 := tenThreeCell[ng_cell] q K 2 1 1 16
      ad (by omega) mode low2 high2 y2
    have inverse2 : q 2=17 ∧ DecimalDigits.carry q (K-3)=1 ∧
        DecimalDigits.carry q 3=1 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell2
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨q2,high3,low3⟩ := inverse2
    have y3 : nextColumns q K 3=9 :=
      congrArg (fun xs : List Nat => xs.getD 3 0) image
    have cell3 := tenThreeCell[ng_cell] q K 3 1 1 9
      ad (by omega) mode low3 high3 y3
    obtain ⟨q3,low4,high4⟩ := tenThreeCore[one_one_nine_cell]
      (q 3) (DecimalDigits.carry q 4) (DecimalDigits.carry q (K-4)) cell3
    have y4 : nextColumns q K 4=1 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) image
    have cell4 := tenThreeCell[ng_cell] q K 4 1 0 1
      ad (by omega) mode low4 high4 y4
    have inverse4 : q 4=0 ∧ DecimalDigits.carry q (K-5)=0 ∧
        DecimalDigits.carry q 5=0 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell4
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨q4,high5,low5⟩ := inverse4
    change [q 0,q 1,q 2,q 3,q 4]=[2,10,17,14,0]
    rw [q0,q1,q2,q3,q4]

private theorem two_ten_seventeen_fourteen_zero_forward_impossible
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 5≤K)
    (image : wordPrefix (nextColumns q K) 5=[2,10,17,14,0]) : False := by
  have y0 : nextColumns q K 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have y1 : nextColumns q K 1=10 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have y2 : nextColumns q K 2=17 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have y3 : nextColumns q K 3=14 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have y4 : nextColumns q K 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) image
  by_cases zero : DecimalDigits.carry q K=0
  · have cell0 := tenThreeCell[ng_cell] q K 0 0 0 2 ad (by omega) zero rfl zero y0
    have inv0 : q 0=1 ∧ DecimalDigits.carry q (K-1)=0 ∧
        DecimalDigits.carry q 1=0 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell0
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨_q0,high1,low1⟩ := inv0
    have cell1 := tenThreeCell[ng_cell] q K 1 0 0 10 ad
      (by omega) zero low1 high1 y1
    have inv1 : q 1=5 ∧ DecimalDigits.carry q (K-2)=0 ∧
        DecimalDigits.carry q 2=0 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell1
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨_q1,high2,low2⟩ := inv1
    have cell2 := tenThreeCell[ng_cell] q K 2 0 0 17 ad
      (by omega) zero low2 high2 y2
    have inv2 : q 2=8 ∧ DecimalDigits.carry q (K-3)=1 ∧
        DecimalDigits.carry q 3=0 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell2
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨_q2,high3,low3⟩ := inv2
    have cell3 := tenThreeCell[ng_cell] q K 3 0 1 14 ad
      (by omega) zero low3 high3 y3
    have inv3 : q 3=17 ∧ DecimalDigits.carry q (K-4)=0 ∧
        DecimalDigits.carry q 4=1 :=
      tenThreeCell[ng_old_inverse] _ _ _ _ _ _ cell3
        (by decide) (by decide) (by decide) (by decide)
    obtain ⟨_q3,high4,low4⟩ := inv3
    have cell4 := tenThreeCell[ng_cell] q K 4 1 0 0 ad
      (by omega) zero low4 high4 y4
    obtain ⟨_bound,abit,bbit,lower,reverse,emission⟩ := cell4
    omega
  · have mode : DecimalDigits.carry q K=1 := by
      have bounded := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
      omega
    obtain ⟨q0,low1⟩ := tenThreePrior[growing_head_small]
      (q 0) (DecimalDigits.carry q 1) (DecimalDigits.carry q (K-1)) 2
      (by decide) (by decide) (tenThreePrior[growing_head] q K 2 ad mode y0)
    change q 0=11 at q0
    have index1 : K-1+1=K := by omega
    have index2 : K-2+1=K-1 := by omega
    have index3 : K-3+1=K-2 := by omega
    have bit1 : DecimalDigits.carry q (K-1)<2 := by
      have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
      omega
    have bit2 : DecimalDigits.carry q (K-2)<2 := by
      have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-2) (by omega)
      omega
    obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 2 8 1 ad
      (by decide) (by omega) mode (by decide) (by decide) (by decide)
      q0 low1 (by simpa only [index1] using mode) y1
    obtain ⟨q2,low3,_terminal⟩ := tenThreeLast[growing_actual_plus_nine_balance]
      q K 2 8 (DecimalDigits.carry q (K-1)) ad
      (by decide) (by omega) mode bit1 q1 low2
      (by rw [index2]) y2
    obtain ⟨q3,low4⟩ := growing_actual_interior_balance
      q K 3 9 5 (DecimalDigits.carry q (K-2)) ad
      (by decide) (by omega) mode (by decide) (by decide) bit2 q2 low3
      (by rw [index3]) y3
    have bound := tenThreeBound[output_bound]
      q K 4 5 (DecimalDigits.carry q (K-3)) 0 ad
      (by decide) (by omega) mode q3 low4 rfl y4
    omega

theorem actual_two_ten_seventeen_fourteen_zero_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,10,17,14,0]) : False := by
  have first : columnSum d W 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have last : columnSum d W 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have wide : 6≤W := by
    apply Nat.le_of_not_lt
    intro small
    have reflected := DecimalDigits.columnSum_symmetric d W 0 (by omega)
    rw [show W-1-0=4 by omega,first,last] at reflected
    omega
  have positive := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,ce,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ ce
  have upper : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image : wordPrefix (nextColumns (columnSum e K) K) 5=[2,10,17,14,0] :=
    (tenThreeGap[prefix_congr] (nextColumns (columnSum e K) K)
      (columnSum d W) W 5 room columns).trans word
  exact two_ten_seventeen_fourteen_zero_forward_impossible
    (columnSum e K) K ad (by omega) image

theorem refine_same_actual_nongrowing_source
    (t W K : Nat) (d e : Nat → Nat) (room : 6≤W)
    (word : wordPrefix (columnSum d W) 5=[10,3,12,9,3])
    (canE : Canonical (orbit 196 (t-1)) e K)
    (widthE : nextWidth (columnSum e K) K=W)
    (columnsE : ∀ i, i<W →
      nextColumns (columnSum e K) K i=columnSum d W i)
    (modeE : DecimalDigits.carry (columnSum e K) K=0) :
    K=W ∧ wordPrefix (columnSum e K) 5=[5,1,16,4,1] ∧
      ∃ f, Canonical (orbit 196 (t-2)) f W ∧
        nextWidth (columnSum f W) W=W ∧
        (∀ i, i<W → nextColumns (columnSum f W) W i=columnSum e W i) ∧
        DecimalDigits.carry (columnSum f W) W=0 ∧
        wordPrefix (columnSum f W) 5=[2,10,17,11,10] := by
  have sameWidth : K=W := by simpa [nextWidth,modeE] using widthE
  subst K
  have adE : Admissible W (columnSum e W) := canonical_admissible _ _ _ canE
  have imageE : wordPrefix (nextColumns (columnSum e W) W) 5=[10,3,12,9,3] :=
    (tenThreeGap[prefix_congr] (nextColumns (columnSum e W) W)
      (columnSum d W) W 5 (by omega) columnsE).trans word
  have rawE := Actual196FourteenSourceNineReturnSlice.nongrowing_prefix (columnSum e W) W 5
    [10,3,12,9,3] adE (by omega) modeE imageE
  obtain ⟨a,abit,sourceE⟩ := first_nongrowing_source _ rawE
  have positiveE := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive (t-1) W e (by omega) canE
  obtain ⟨f,J,cf0,widthF,columnsF⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (t-1) W e positiveE canE
  have adF : Admissible J (columnSum f J) := canonical_admissible _ _ _ cf0
  have upperF : nextWidth (columnSum f J) J≤J+1 := by
    unfold nextWidth
    split <;> omega
  have imageF : wordPrefix (nextColumns (columnSum f J) J) 5=[5,1,16,4+5*a,1] :=
    (tenThreeGap[prefix_congr] (nextColumns (columnSum f J) J)
      (columnSum e W) W 5 (by omega) columnsF).trans sourceE
  have noGrowth : ∀ s, OverflowTail [1,16,4+5*a,1] s 14 1 1 → False := by
    intro s history
    obtain ⟨x,z,_r,_list,_bound,zBit,reverse,emit,_tail⟩ := Actual196FourteenSourceNineReturnSlice.overflow_uncons history
    have bound :=
      (Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
        5 1 1 x z (by decide) zBit reverse emit).1
    omega
  have modeF : DecimalDigits.carry (columnSum f J) J=0 :=
    Actual196FourteenSourceNineReturnSlice.short_forward_nongrowing 5 [1,16,4+5*a,1] (by decide) (by decide)
      noGrowth (columnSum f J) J adF (by change 5≤J; omega) imageF
  have sameF : J=W := by simpa [nextWidth,modeF] using widthF
  subst J
  have cf : Canonical (orbit 196 (t-2)) f W := by
    simpa only [Nat.sub_sub] using cf0
  have sourceF := second_nongrowing_source (columnSum f W) W a abit adF
    (by omega) modeF imageF
  have zero : a=0 := by
    apply Classical.byContradiction
    intro nonzero
    have one : a=1 := by omega
    subst a
    exact actual_two_ten_seventeen_fourteen_zero_impossible
      (t-2) W f (by omega) cf sourceF
  subst a
  exact ⟨rfl,sourceE,f,cf,widthF,columnsF,modeF,sourceF⟩

#print axioms actual_two_ten_seventeen_fourteen_zero_impossible
#print axioms refine_same_actual_nongrowing_source
end P196.Actual196NongrowthAdjacency.TenThreeTwelveNineNongrowingHistory
