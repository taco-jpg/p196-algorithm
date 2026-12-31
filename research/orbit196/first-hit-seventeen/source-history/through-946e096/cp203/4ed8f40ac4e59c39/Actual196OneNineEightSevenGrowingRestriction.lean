import P196.Actual196BSecondNongrowingRootOneLowFourStepMode
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
Actual incoming restriction for the retained [1,9,8,7] word.
The predecessor extraction follows the attributed D-bit utility; all
new exclusions use the same canonical predecessor and full step map.
No finite inverse table is introduced.
-/
namespace Actual196OneNineEightSevenGrowingRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Exact utility body from the prior D-bit source; no new mathematical credit.
private theorem actual_previous_3_prefix (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 3≤K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      wordPrefix (nextColumns (columnSum e K) K) 3=wordPrefix (columnSum d L) 3 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  refine ⟨e,K,he,by omega,by omega,hwidth,hcols,?_⟩
  change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,nextColumns (columnSum e K) K 2]=[columnSum d L 0,columnSum d L 1,columnSum d L 2]
  rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]

private theorem actual_previous_4_prefix (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 4≤K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      wordPrefix (nextColumns (columnSum e K) K) 4=wordPrefix (columnSum d L) 4 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  refine ⟨e,K,he,by omega,by omega,hwidth,hcols,?_⟩
  change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
    nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
  rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega)]

private theorem one_seven_small_g_false (B : Nat) (s : List Nat)
    (hB : B≤4) (h : OverflowTail [7,B] s 10 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,_hb,hq,hy1,hv1,_tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨haa,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 6 1 a p q (by decide) (by decide) (by decide)
      ha hp hq hy0 hv0 hy1
  rw [hca,haa] at hv1
  rw [haa] at hy1
  have hbnd :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      6 p B b q hp hq hy1 hv1
  omega

private theorem actual_one_seven_small_impossible
    (t L B : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hB : B≤4) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,7,B]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d hL hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 3=[1,7,B] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 3=wordPrefix (columnSum d L) 3 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2]=[columnSum d L 0,columnSum d L 1,columnSum d L 2]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
      _ = [1,7,B] := hp
  have frame := growing_prefix_frame 1 [7,B] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 3≤K; omega) hg hip
  exact one_seven_small_g_false B _ hB frame.2

private theorem two_fourteen_ng_small (C : Nat) (s : List Nat)
    (hC : C≤9) (h : NoOverflow [2,14,C] s 0 0) :
    ∃ B, B≤4 ∧ s=[1,7,B] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [14,C] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=7 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [C] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hc4 : c≤4 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  have hnil : s3=[] := by cases tail2; rfl
  refine ⟨c,hc4,?_⟩
  rw [hs0,hs1,hs2,hnil,hav,hbv]

private theorem two_fourteen_g_false (p s : List Nat)
    (h : OverflowTail (14::p) s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      2 1 14 a z (by decide) hz hy hv
  omega

theorem actual_two_fourteen_small_third_impossible
    (t L C : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hC : C≤9) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,14,C]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_3_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[2,14,C] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [2,14,C] ha hK hzero hip'
    obtain ⟨B,hB,hpre⟩ := two_fourteen_ng_small C _ hC rel
    exact actual_one_seven_small_impossible (t-1) K B e (by omega) hB he hpre
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 2 [14,C] q K ha
      (by change 3≤K; exact hK) hg hip'
    exact two_fourteen_g_false [C] _ frame.2

private theorem five_eight_ng_small (C : Nat) (s : List Nat)
    (h : NoOverflow [5,8,C] s 0 0) :
    ∃ B, B≤9 ∧ s=[2,14,B] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=2 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [8,C] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=14 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [C] s2 1 0 at tail1
  obtain ⟨c,r,s3,hs2,_hc,_hr,hy2,_hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hc9 : c≤9 := by
    simp only [SevenColumn.carry] at hy2
    omega
  have hnil : s3=[] := by cases tail2; rfl
  refine ⟨c,hc9,?_⟩
  rw [hs0,hs1,hs2,hnil,hav,hbv]

theorem actual_five_eight_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[5,8]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 3≤K ∧ t-1<t ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,_hip⟩ :=
    actual_previous_3_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have h0 : columnSum d L 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hip : wordPrefix (nextColumns q K) 3=[5,8,columnSum d L 2] := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2]=
      [5,8,columnSum d L 2]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),h0,h1]
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [5,8,columnSum d L 2] ha hK hzero hip
    obtain ⟨B,hB,hpre⟩ := five_eight_ng_small _ _ rel
    exact False.elim (actual_two_fourteen_small_third_impossible
      (t-1) K B e (by omega) hB he hpre)
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_neg hzero] at hwidth
      exact hwidth
    exact ⟨e,K,he,hK,ht,hKL,hwidth,hcols,hg⟩


private theorem five_four_zero_ng_false (s : List Nat)
    (h : NoOverflow [5,4,0] s 0 0) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=2 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [4,0] s1 0 1 at tail0
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=12 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [0] s2 1 0 at tail1
  obtain ⟨c,r,_s3,_hs2,hc,hr,hy2,hv2,_tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
  omega

private theorem five_four_zero_g_false (s : List Nat)
    (h : OverflowTail [4,0] s 14 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,_hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,_hb,hq,hy1,hv1,_tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  have hapq : a=9 ∧ p=0 ∧ q=0 := by
    have h14p : (14+p)/10=1 := by omega
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv0 hy1
    omega
  rcases hapq with ⟨hav,_hpv,hqv⟩
  rw [hav,hqv] at hv1
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod] at hv1
  omega

private theorem actual_five_four_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,4,0]) : False := by
  obtain ⟨e,K,he,hK,_ht,_hwidth,_hcols,hip⟩ :=
    actual_previous_3_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[5,4,0] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [5,4,0] ha hK hzero hip'
    exact five_four_zero_ng_false _ rel
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 5 [4,0] q K ha
      (by change 3≤K; exact hK) hg hip'
    exact five_four_zero_g_false _ frame.2

private theorem ten_eight_zero_ng (s : List Nat)
    (h : NoOverflow [10,8,0] s 0 0) : s=[5,4,0] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=5 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [8,0] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=4 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [0] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hc0 : c=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,hav,hbv,hc0]

private theorem ten_eight_zero_g_false (s : List Nat)
    (h : OverflowTail [8,0] s 9 0 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,_hb,hq,hy1,hv1,_tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  have hap : a=18 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0 hy1
    omega
  rcases hap with ⟨hav,_hpv⟩
  rw [hav] at hv1
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.reduceAdd,
    Nat.add_zero,Nat.reduceDiv] at hv1
  omega

private theorem actual_ten_eight_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[10,8,0]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_3_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[10,8,0] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [10,8,0] ha hK hzero hip'
    have hpre := ten_eight_zero_ng _ rel
    exact actual_five_four_zero_impossible (t-1) K e (by omega) he hpre
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 10 [8,0] q K ha
      (by change 3≤K; exact hK) hg hip'
    exact ten_eight_zero_g_false _ frame.2

private theorem five_eight_ten_three_g_false (s : List Nat)
    (h : OverflowTail [8,10,3] s 14 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨c,r,_s3,_hs2,_hc,hr,hy2,hv2,_tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨haa,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 3 1 a p q (by decide) (by decide) (by decide)
      ha hp hq hy0 hv0 hy1
  rw [hca,haa] at hv1
  rw [haa] at hy1
  obtain ⟨hbb,hcb⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      3 7 p b q r (by decide) (by decide) hp
      hb hq hr hy1 hv1 hy2
  rw [hca,hcb,hbb] at hv2
  rw [hbb] at hy2
  have hbnd :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      7 q 3 c r hq hr hy2 hv2
  omega

private theorem five_eight_nine_eighteen_g_false (s : List Nat)
    (h : OverflowTail [8,9,18] s 14 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨c,r,_s3,_hs2,_hc,hr,hy2,hv2,_tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨haa,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 3 1 a p q (by decide) (by decide) (by decide)
      ha hp hq hy0 hv0 hy1
  rw [hca,haa] at hv1
  rw [haa] at hy1
  obtain ⟨hbb,hcb⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      3 6 p b q r (by decide) (by decide) hp
      hb hq hr hy1 hv1 hy2
  rw [hca,hcb,hbb] at hv2
  rw [hbb] at hy2
  have hbnd :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      6 q 18 c r hq hr hy2 hv2
  omega

private theorem five_eight_fourteen_g_false (s : List Nat)
    (h : OverflowTail [8,14] s 14 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,_hb,hq,hy1,hv1,_tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨haa,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 3 1 a p q (by decide) (by decide) (by decide)
      ha hp hq hy0 hv0 hy1
  rw [hca,haa] at hv1
  rw [haa] at hy1
  have hbnd :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      3 p 14 b q hp hq hy1 hv1
  omega


private theorem actual_five_eight_ten_three_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,8,10,3]) : False := by
  have hp2 := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum d L) 2=[5,8] at hp2
  obtain ⟨e,K,he,_hK,_ht,hKL,_hwidth,hcols,hg⟩ :=
    actual_five_eight_growing_predecessor t L d (by omega) hd hp2
  have hip : wordPrefix (nextColumns (columnSum e K) K) 4=[5,8,10,3] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 4=wordPrefix (columnSum d L) 4 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega)]
      _ = [5,8,10,3] := hp
  have frame := growing_prefix_frame 5 [8,10,3] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 4≤K; omega) hg hip
  exact five_eight_ten_three_g_false _ frame.2

private theorem actual_five_eight_nine_eighteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,8,9,18]) : False := by
  have hp2 := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum d L) 2=[5,8] at hp2
  obtain ⟨e,K,he,_hK,_ht,hKL,_hwidth,hcols,hg⟩ :=
    actual_five_eight_growing_predecessor t L d (by omega) hd hp2
  have hip : wordPrefix (nextColumns (columnSum e K) K) 4=[5,8,9,18] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 4=wordPrefix (columnSum d L) 4 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega)]
      _ = [5,8,9,18] := hp
  have frame := growing_prefix_frame 5 [8,9,18] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 4≤K; omega) hg hip
  exact five_eight_nine_eighteen_g_false _ frame.2

private theorem actual_five_eight_fourteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,8,14]) : False := by
  have hp2 := congrArg (fun xs : List Nat => xs.take 2) hp
  change wordPrefix (columnSum d L) 2=[5,8] at hp2
  obtain ⟨e,K,he,hK,_ht,_hKL,_hwidth,hcols,hg⟩ :=
    actual_five_eight_growing_predecessor t L d hL hd hp2
  have hip : wordPrefix (nextColumns (columnSum e K) K) 3=[5,8,14] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 3=wordPrefix (columnSum d L) 3 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
      _ = [5,8,14] := hp
  have frame := growing_prefix_frame 5 [8,14] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 3≤K; exact hK) hg hip
  exact five_eight_fourteen_g_false _ frame.2

private theorem ten_seventeen_g_false (p s : List Nat)
    (h : OverflowTail (17::p) s 9 0 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hz1 : z=1 := by
    simp only [SevenColumn.carry] at hy
    omega
  rw [hz1] at hv
  simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at hv
  omega

private theorem ten_seventeen_zero_seven_ng (s : List Nat)
    (h : NoOverflow [10,17,0,7] s 0 0) : s=[5,8,10,3] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=5 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [17,0,7] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=8 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [0,7] s2 0 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=10 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [7] s3 1 0 at tail2
  obtain ⟨d,u,s4,hs3,hd,hu,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hd3 : d=3 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,hav,hbv,hcv,hd3]

private theorem actual_ten_seventeen_zero_seven_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,17,0,7]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_4_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 4=[10,17,0,7] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 4 [10,17,0,7] ha hK hzero hip'
    have hpre := ten_seventeen_zero_seven_ng _ rel
    exact actual_five_eight_ten_three_impossible (t-1) K e (by omega) he hpre
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 10 [17,0,7] q K ha
      (by change 4≤K; exact hK) hg hip'
    exact ten_seventeen_g_false [0,7] _ frame.2

private theorem ten_seventeen_nine_sixteen_ng (s : List Nat)
    (h : NoOverflow [10,17,9,16] s 0 0) :
    s=[5,8,9,18] ∨ s=[5,8,14,17] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=5 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [17,9,16] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=8 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [9,16] s2 0 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : (c=9 ∧ r=1) ∨ (c=14 ∧ r=1) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩ | ⟨hcv,hrv⟩
  · rw [hcv,hrv] at tail2
    change NoOverflow [16] s3 0 1 at tail2
    obtain ⟨d,u,s4,hs3,hd,hu,hy3,hv3,tail3⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
    have hd18 : d=18 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
      omega
    have hnil : s4=[] := by cases tail3; rfl
    left
    rw [hs0,hs1,hs2,hs3,hnil,hav,hbv,hcv,hd18]
  · rw [hcv,hrv] at tail2
    change NoOverflow [16] s3 1 1 at tail2
    obtain ⟨d,u,s4,hs3,hd,hu,hy3,hv3,tail3⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
    have hd17 : d=17 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    have hnil : s4=[] := by cases tail3; rfl
    right
    rw [hs0,hs1,hs2,hs3,hnil,hav,hbv,hcv,hd17]

private theorem actual_ten_seventeen_nine_sixteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,17,9,16]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_4_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 4=[10,17,9,16] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 4 [10,17,9,16] ha hK hzero hip'
    rcases ten_seventeen_nine_sixteen_ng _ rel with hpre | hpre
    · exact actual_five_eight_nine_eighteen_impossible (t-1) K e (by omega) he hpre
    · have hpre3 := congrArg (fun xs : List Nat => xs.take 3) hpre
      change wordPrefix (columnSum e K) 3=[5,8,14] at hpre3
      exact actual_five_eight_fourteen_impossible (t-1) K e (by omega) he hpre3
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 10 [17,9,16] q K ha
      (by change 4≤K; exact hK) hg hip'
    exact ten_seventeen_g_false [9,16] _ frame.2


private theorem one_nine_eight_seven_g_source (s : List Nat)
    (h : OverflowTail [9,8,7] s 10 1 1) :
    ∃ p q r, p<2 ∧ q<2 ∧ r<2 ∧ q≤p ∧ q≤r ∧
      s=[8+9*p,9*q,7+9*r] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨n,hn,hreverse⟩ := tail2.outer_carry
  obtain ⟨haa,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 8 1 a p q (by decide) (by decide) (by decide)
      ha hp hq hy0 hv0 hy1
  rw [hca,haa] at hv1
  rw [haa] at hy1
  obtain ⟨hbb,hcb,hqp⟩ := growing_equal_balance
    8 p b q r hp hb hq hr hy1 hv1 hy2
  rw [hca,hcb,hbb] at hv2
  rw [hbb] at hy2
  have hy2' : SevenColumn.carry (0+9*q) r=q := by
    simpa only [Nat.zero_add] using hy2
  have hv2' : 7=lowDigit c q+lowDigit (0+9*q) r := by
    simpa only [Nat.zero_add] using hv2
  obtain ⟨hcc,_hcarry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      0 7 q c r n (by decide) (by decide) hq
      hc hr hn hy2' hv2' hreverse
  have hqr : q≤r := by
    simp only [SevenColumn.carry] at hy2
    omega
  have hnil : s3=[] := by cases tail2; rfl
  refine ⟨p,q,r,hp,hq,hr,hqp,hqr,?_⟩
  rw [hs0,hs1,hs2,hnil,haa,hbb,hcc]

theorem actual_one_nine_eight_seven_growing_source
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,9,8,7]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ t-1<t ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[10,17,0,16] := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 4=[1,9,8,7] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 4=wordPrefix (columnSum d L) 4 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega)]
      _ = [1,9,8,7] := hp
  have frame := growing_prefix_frame 1 [9,8,7] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 4≤K; omega) hg hip
  obtain ⟨p,q,r,hpbit,hqbit,hrbit,hqp,hqr,hshape⟩ :=
    one_nine_eight_seven_g_source _ frame.2
  change segment (columnSum e K) 1 3=[8+9*p,9*q,7+9*r] at hshape
  have hfirst : columnSum e K 0=10 := frame.1
  have hpre : wordPrefix (columnSum e K) 4=[10,8+9*p,9*q,7+9*r] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 3 =
      [10,8+9*p,9*q,7+9*r]
    rw [hfirst,hshape]
  have hp1 : p=1 := by
    by_cases hp0 : p=0
    · have hq0 : q=0 := by omega
      have hpre3 := congrArg (fun xs : List Nat => xs.take 3) hpre
      rw [hp0,hq0] at hpre3
      change wordPrefix (columnSum e K) 3=[10,8,0] at hpre3
      exact False.elim (actual_ten_eight_zero_impossible (t-1) K e (by omega) he hpre3)
    · omega
  have hq0 : q=0 := by
    by_cases hq0 : q=0
    · exact hq0
    · have hq1 : q=1 := by omega
      have hr1 : r=1 := by omega
      have hpre' := hpre
      rw [hp1,hq1,hr1] at hpre'
      change wordPrefix (columnSum e K) 4=[10,17,9,16] at hpre'
      exact False.elim
        (actual_ten_seventeen_nine_sixteen_impossible (t-1) K e (by omega) he hpre')
  have hr1 : r=1 := by
    by_cases hr0 : r=0
    · have hpre' := hpre
      rw [hp1,hq0,hr0] at hpre'
      change wordPrefix (columnSum e K) 4=[10,17,0,7] at hpre'
      exact False.elim
        (actual_ten_seventeen_zero_seven_impossible (t-1) K e (by omega) he hpre')
    · omega
  refine ⟨e,K,he,by omega,by omega,hKL,hwidth,hcols,hg,?_⟩
  simpa only [hp1,hq0,hr1,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hpre

#print axioms actual_two_fourteen_small_third_impossible
#print axioms actual_five_eight_growing_predecessor
#print axioms actual_one_nine_eight_seven_growing_source

end Actual196OneNineEightSevenGrowingRestriction
