import Lean
import P196.Actual196OneNineEightSevenGrowingRestriction

/-!
The neighboring actual fourth-eight prefix keeps the SAME genuine
growing predecessor. Exact private obstructions in the fourth-seven
module are imported by their defining Lean4.19 private names.
No old helper proof or inverse table is repeated.
-/
namespace Actual196OneNineEightEightGrowingRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "hSevenPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196OneNineEightSevenGrowingRestriction
    (`Actual196OneNineEightSevenGrowingRestriction ++ n.getId)))

private theorem ten_seventeen_zero_eight_ng (s : List Nat)
    (h : NoOverflow [10,17,0,8] s 0 0) : s=[5,8,10,3] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=5 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [17,0,8] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=8 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [0,8] s2 0 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=10 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [8] s3 1 0 at tail2
  obtain ⟨d,u,s4,hs3,hd,hu,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hd3 : d=3 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,hav,hbv,hcv,hd3]

private theorem ten_seventeen_nine_seventeen_ng (s : List Nat)
    (h : NoOverflow [10,17,9,17] s 0 0) :
    s=[5,8,9,18] ∨ s=[5,8,14,18] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=5 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [17,9,17] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=8 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [9,17] s2 0 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : (c=9 ∧ r=1) ∨ (c=14 ∧ r=1) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩ | ⟨hcv,hrv⟩
  · rw [hcv,hrv] at tail2
    change NoOverflow [17] s3 0 1 at tail2
    obtain ⟨d,u,s4,hs3,hd,hu,hy3,hv3,tail3⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
    have hd18 : d=18 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
      omega
    have hnil : s4=[] := by cases tail3; rfl
    left
    rw [hs0,hs1,hs2,hs3,hnil,hav,hbv,hcv,hd18]
  · rw [hcv,hrv] at tail2
    change NoOverflow [17] s3 1 1 at tail2
    obtain ⟨d,u,s4,hs3,hd,hu,hy3,hv3,tail3⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
    have hd18 : d=18 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    have hnil : s4=[] := by cases tail3; rfl
    right
    rw [hs0,hs1,hs2,hs3,hnil,hav,hbv,hcv,hd18]

private theorem actual_ten_seventeen_zero_eight_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,17,0,8]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    (hSevenPrior% actual_previous_4_prefix) t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 4=[10,17,0,8] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 4 [10,17,0,8] ha hK hzero hip'
    have hpre := ten_seventeen_zero_eight_ng _ rel
    exact (hSevenPrior% actual_five_eight_ten_three_impossible) (t-1) K e (by omega) he hpre
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 10 [17,0,8] q K ha
      (by change 4≤K; exact hK) hg hip'
    exact (hSevenPrior% ten_seventeen_g_false) [0,8] _ frame.2

private theorem actual_ten_seventeen_nine_seventeen_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,17,9,17]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    (hSevenPrior% actual_previous_4_prefix) t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 4=[10,17,9,17] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 4 [10,17,9,17] ha hK hzero hip'
    rcases ten_seventeen_nine_seventeen_ng _ rel with hpre | hpre
    · exact (hSevenPrior% actual_five_eight_nine_eighteen_impossible) (t-1) K e (by omega) he hpre
    · have hpre3 := congrArg (fun xs : List Nat => xs.take 3) hpre
      change wordPrefix (columnSum e K) 3=[5,8,14] at hpre3
      exact (hSevenPrior% actual_five_eight_fourteen_impossible) (t-1) K e (by omega) he hpre3
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 10 [17,9,17] q K ha
      (by change 4≤K; exact hK) hg hip'
    exact (hSevenPrior% ten_seventeen_g_false) [9,17] _ frame.2

private theorem one_nine_eight_eight_g_source (s : List Nat)
    (h : OverflowTail [9,8,8] s 10 1 1) :
    ∃ p q r, p<2 ∧ q<2 ∧ r<2 ∧ q≤p ∧ q≤r ∧
      s=[8+9*p,9*q,8+9*r] := by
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
  have hv2' : 8=lowDigit c q+lowDigit (0+9*q) r := by
    simpa only [Nat.zero_add] using hv2
  obtain ⟨hcc,_hcarry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      0 8 q c r n (by decide) (by decide) hq
      hc hr hn hy2' hv2' hreverse
  have hqr : q≤r := by
    simp only [SevenColumn.carry] at hy2
    omega
  have hnil : s3=[] := by cases tail2; rfl
  refine ⟨p,q,r,hp,hq,hr,hqp,hqr,?_⟩
  rw [hs0,hs1,hs2,hnil,haa,hbb,hcc]

theorem actual_one_nine_eight_eight_growing_source
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,9,8,8]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ t-1<t ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[10,17,0,17] := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 4=[1,9,8,8] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 4=wordPrefix (columnSum d L) 4 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega)]
      _ = [1,9,8,8] := hp
  have frame := growing_prefix_frame 1 [9,8,8] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 4≤K; omega) hg hip
  obtain ⟨p,q,r,hpbit,hqbit,hrbit,hqp,hqr,hshape⟩ :=
    one_nine_eight_eight_g_source _ frame.2
  change segment (columnSum e K) 1 3=[8+9*p,9*q,8+9*r] at hshape
  have hfirst : columnSum e K 0=10 := frame.1
  have hpre : wordPrefix (columnSum e K) 4=[10,8+9*p,9*q,8+9*r] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 3 =
      [10,8+9*p,9*q,8+9*r]
    rw [hfirst,hshape]
  have hp1 : p=1 := by
    by_cases hp0 : p=0
    · have hq0 : q=0 := by omega
      have hpre3 := congrArg (fun xs : List Nat => xs.take 3) hpre
      rw [hp0,hq0] at hpre3
      change wordPrefix (columnSum e K) 3=[10,8,0] at hpre3
      exact False.elim ((hSevenPrior% actual_ten_eight_zero_impossible) (t-1) K e (by omega) he hpre3)
    · omega
  have hq0 : q=0 := by
    by_cases hq0 : q=0
    · exact hq0
    · have hq1 : q=1 := by omega
      have hr1 : r=1 := by omega
      have hpre' := hpre
      rw [hp1,hq1,hr1] at hpre'
      change wordPrefix (columnSum e K) 4=[10,17,9,17] at hpre'
      exact False.elim
        (actual_ten_seventeen_nine_seventeen_impossible (t-1) K e (by omega) he hpre')
  have hr1 : r=1 := by
    by_cases hr0 : r=0
    · have hpre' := hpre
      rw [hp1,hq0,hr0] at hpre'
      change wordPrefix (columnSum e K) 4=[10,17,0,8] at hpre'
      exact False.elim
        (actual_ten_seventeen_zero_eight_impossible (t-1) K e (by omega) he hpre')
    · omega
  refine ⟨e,K,he,by omega,by omega,hKL,hwidth,hcols,hg,?_⟩
  simpa only [hp1,hq0,hr1,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using hpre

#print axioms actual_one_nine_eight_eight_growing_source

end Actual196OneNineEightEightGrowingRestriction
