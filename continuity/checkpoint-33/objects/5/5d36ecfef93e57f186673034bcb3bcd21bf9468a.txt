import P196.Actual196BSecondNongrowingRootOneLowFourStepMode
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
A conditional actual obstruction for the fourth-four nongrowing branch.
The sixth bound is essential: [4,16,14,4,7,7+v] descends to
[2,8,7,2,3,13+v]. Its growing sixth output is at most twelve;
its nongrowing branch reaches the impossible actual [1,4,3,11].
The fourth-nine/source-nine branch is outside this theorem.
-/
namespace Actual196FourSixteenFourteenLowFourthHighSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem one_four_three_eleven_g_false (s : List Nat)
    (h : OverflowTail [4,3,11] s 10 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨c,r,_s3,_hs2,_hc,hr,hy2,hv2,_tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨ha3,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 3 1 a p q (by decide) (by decide) (by decide)
      ha hp hq hy0 hv0 hy1
  rw [hca,ha3] at hv1
  rw [ha3] at hy1
  obtain ⟨hb9,hcb,_hqp⟩ := growing_equal_balance
    3 p b q r hp hb hq hr hy1 hv1 hy2
  rw [hca,hcb,hb9] at hv2
  rw [hb9] at hy2
  have hy2' : SevenColumn.carry (0+9*q) r=q := by
    simpa only [Nat.zero_add] using hy2
  have hv2' : 11=lowDigit c q+lowDigit (0+9*q) r := by
    simpa only [Nat.zero_add] using hv2
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      0 q 11 c r hq hr hy2' hv2'
  omega

theorem actual_one_four_three_eleven_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,4,3,11]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 4=[1,4,3,11] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 4=wordPrefix (columnSum d L) 4 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega)]
      _ = [1,4,3,11] := hp
  have frame := growing_prefix_frame 1 [4,3,11] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 4≤K; omega) hg hip
  exact one_four_three_eleven_g_false _ frame.2

private theorem two_eight_seven_two_ng (s : List Nat)
    (h : NoOverflow [2,8,7,2] s 0 0) : s=[1,4,3,11] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨ha1,hp0⟩
  rw [ha1,hp0] at tail0
  change NoOverflow [8,7,2] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=4 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hb4,hq0⟩
  rw [hb4,hq0] at tail1
  change NoOverflow [7,2] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=3 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hc3,hr1⟩
  rw [hc3,hr1] at tail2
  change NoOverflow [2] s3 0 1 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hd11 : d=11 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,ha1,hb4,hc3,hd11]

private theorem two_eight_seven_two_three_g_bound
    (F : Nat) (s : List Nat)
    (h : OverflowTail [8,7,2,3,F] s 11 1 1) : F≤12 := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨c,r,s3,_hs2,hc,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨d,z,s4,_hs3,hd,hz,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨e,n,_s5,_hs4,_he,hn,hy4,hv4,_tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail3
  obtain ⟨ha6,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      2 6 1 a p q (by decide) (by decide) (by decide)
      ha hp hq hy0 hv0 hy1
  rw [hca,ha6] at hv1
  rw [ha6] at hy1
  obtain ⟨hb1,hcb⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      6 1 p b q r (by decide) (by decide) hp hb hq hr hy1 hv1 hy2
  rw [hca,hcb,hb1] at hv2
  rw [hb1] at hy2
  obtain ⟨hc1,hcc⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 1 q c r z (by decide) (by decide) hq hc hr hz hy2 hv2 hy3
  rw [hca,hcb,hcc,hc1] at hv3
  rw [hc1] at hy3
  obtain ⟨hd2,hcd⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 2 r d z n (by decide) (by decide) hr hd hz hn hy3 hv3 hy4
  rw [hca,hcb,hcc,hcd,hd2] at hv4
  rw [hd2] at hy4
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      2 z F e n hz hn hy4 hv4
  omega

theorem actual_two_eight_seven_two_three_large_sixth_impossible
    (t L F : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hF : 13≤F)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,8,7,2,3,F]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hwidth
  change ∀ i, i<L → nextColumns q K i=columnSum d L i at hcols
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hip : wordPrefix (nextColumns q K) 6=[2,8,7,2,3,F] := by
    calc
      wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,
            columnSum d L 3,columnSum d L 4,columnSum d L 5]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
      _ = [2,8,7,2,3,F] := hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,hzero] using hwidth
    have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip
    change wordPrefix (nextColumns q K) 4=[2,8,7,2] at hip4
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 4 [2,8,7,2] ha (by omega) hzero hip4
    have hp' := two_eight_seven_two_ng _ rel
    exact actual_one_four_three_eleven_impossible (t-1) K e (by omega) he hp'
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 2 [8,7,2,3,F] q K ha
      (by change 6≤K; exact hK) hg hip
    have hbound := two_eight_seven_two_three_g_bound F _ frame.2
    omega

private theorem four_sixteen_high_sixth_ng
    (v : Nat) (s : List Nat) (hv : v<2)
    (h : NoOverflow [4,16,14,4,7,7+v] s 0 0) :
    s=[2,8,7,2,3,13+v] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=2 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨ha2,hp0⟩
  rw [ha2,hp0] at tail0
  change NoOverflow [16,14,4,7,7+v] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=8 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hb8,hq0⟩
  rw [hb8,hq0] at tail1
  change NoOverflow [14,4,7,7+v] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=7 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hc7,hr0⟩
  rw [hc7,hr0] at tail2
  change NoOverflow [4,7,7+v] s3 0 0 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=2 ∧ z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hd2,hz0⟩
  rw [hd2,hz0] at tail3
  change NoOverflow [7,7+v] s4 0 0 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : e=3 ∧ n=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen with ⟨he3,hn1⟩
  rw [he3,hn1] at tail4
  change NoOverflow [7+v] s5 0 1 at tail4
  obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have hf13 : f=13+v := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
    rcases (show v=0 ∨ v=1 by omega) with hv0 | hv1
    · rw [hv0] at hv5 ⊢
      omega
    · rw [hv1] at hv5 ⊢
      omega
  have hnil : s6=[] := by cases tail5; rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,ha2,hb8,hc7,hd2,he3,hf13]

private theorem four_sixteen_g_false (p s : List Nat)
    (h : OverflowTail (16::p) s 13 1 1) : False := by
  obtain ⟨a,z,_s1,_hs0,_ha,hz,_hy,hv,_tail⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hlow : lowDigit a 1≤9 := by
    unfold SevenColumn.lowDigit
    omega
  have hdelay : lowDigit 13 z≤4 := by
    unfold SevenColumn.lowDigit
    omega
  omega

theorem actual_four_sixteen_fourteen_four_seven_high_sixth_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,16,14,4,7,7+v]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hwidth
  change ∀ i, i<L → nextColumns q K i=columnSum d L i at hcols
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hip : wordPrefix (nextColumns q K) 6=[4,16,14,4,7,7+v] := by
    calc
      wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,
            columnSum d L 3,columnSum d L 4,columnSum d L 5]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
      _ = [4,16,14,4,7,7+v] := hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,hzero] using hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 6 [4,16,14,4,7,7+v] ha hK hzero hip
    have hp' := four_sixteen_high_sixth_ng v _ hv rel
    exact actual_two_eight_seven_two_three_large_sixth_impossible
      (t-1) K (13+v) e (by omega) (by omega) he hp'
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 4 [16,14,4,7,7+v] q K ha
      (by change 6≤K; exact hK) hg hip
    exact four_sixteen_g_false _ _ frame.2

#print axioms actual_one_four_three_eleven_impossible
#print axioms actual_two_eight_seven_two_three_large_sixth_impossible
#print axioms actual_four_sixteen_fourteen_four_seven_high_sixth_impossible

end Actual196FourSixteenFourteenLowFourthHighSixth
