import P196.Actual196BSecondNongrowingRootOneLowFourStepMode
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
The actual incoming word [11,6+9*a,1+9*b,3,9,18] forces a=b=1.
Both fifth-source-nine alternatives are retained in the local equations.
The actual [5,17,14,11,4,9] arm is excluded only by its SAME genuine
predecessors, leaving the SAME source [5,17,14,11,9,8].
Every canonical predecessor, time, width and complete map is retained.
No finite inverse table is evaluated.
-/
namespace Actual196ElevenSixOneHighSixthBits

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_eighteen_zero_one_false
    (a z : Nat) (ha : a<19) (hz : z<2)
    (hy : SevenColumn.carry a z=1)
    (hv : 18=lowDigit a 0+lowDigit a z) : False := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
  have hlarge : 9≤a := by omega
  by_cases hnine : a=9
  · have hz1 : z=1 := by omega
    rw [hnine,hz1] at hv
    change (18 : Nat)=9 at hv
    omega
  · have ha10 : 10≤a := by omega
    have hmod0 : a%10=a-10 := by omega
    have hmodz : (a+z)%10=a+z-10 := by omega
    rw [hmod0,hmodz] at hv
    omega

private theorem one_eight_five_g_false (s : List Nat)
    (h : OverflowTail [8,5] s 10 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,_hb,hq,hy1,hv1,_tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨ha7,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 7 1 a p q (by decide) (by decide) (by decide)
      ha hp hq hy0 hv0 hy1
  rw [hca,ha7] at hv1
  rw [ha7] at hy1
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      7 p 5 b q hp hq hy1 hv1
  omega

private theorem two_sixteen_g_false (p s : List Nat)
    (h : OverflowTail (16::p) s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      2 1 16 a z (by decide) hz hy hv
  omega

private theorem five_thirteen_small_g_false (v : Nat) (p s : List Nat)
    (hvsmall : v≤4)
    (h : OverflowTail (13::v::p) s 14 1 1) : False := by
  obtain ⟨a,z,s1,_hs0,ha,hz,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,r,_s2,_hs1,_hb,hr,hy1,hv1,_tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨ha8,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      5 8 1 a z r (by decide) (by decide) (by decide)
      ha hz hr hy0 hv0 hy1
  rw [hca,ha8] at hv1
  rw [ha8] at hy1
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      8 z v b r hz hr hy1 hv1
  omega

private theorem two_sixteen_eleven_ng (s : List Nat)
    (h : NoOverflow [2,16,11] s 0 0) : s=[1,8,5] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [16,11] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=8 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [11] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=5 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [] s3 0 1 at tail2
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,hav,hbv,hcv]

private theorem five_thirteen_four_ng (s : List Nat)
    (h : NoOverflow [5,13,4] s 0 0) : s=[2,16,11] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=2 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [13,4] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=16 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [4] s2 1 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=11 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [] s3 1 1 at tail2
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,hav,hbv,hcv]

private theorem eleven_six_ten_three_nine_eighteen_ng (s : List Nat)
    (h : NoOverflow [11,6,10,3,9,18] s 0 0) : s=[5,13,4,11,14,8] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=5 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [6,10,3,9,18] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=13 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [10,3,9,18] s2 1 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=4 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [3,9,18] s3 0 1 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=11 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [9,18] s4 1 1 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : e=14 ∧ n=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen with ⟨hev,hnv⟩
  rw [hev,hnv] at tail4
  change NoOverflow [18] s5 1 0 at tail4
  obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have hfm : f=8 ∧ m=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
    omega
  rcases hfm with ⟨hfv,hmv⟩
  rw [hfv,hmv] at tail5
  change NoOverflow [] s6 0 1 at tail5
  have hnil : s6=[] := by cases tail5; rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,hev,hfv]

private theorem eleven_six_one_three_nine_eighteen_ng (s : List Nat)
    (h : NoOverflow [11,6,1,3,9,18] s 0 0) :
    s=[5,13,0,1,14,18] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=5 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [6,1,3,9,18] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=13 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [1,3,9,18] s2 1 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=0 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [3,9,18] s3 0 0 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=1 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [9,18] s4 0 1 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : n=1 ∧ (e=9 ∨ e=14) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  have he14 : e=14 := by
    rcases hen.2 with he9 | he14
    · rw [he9,hen.1] at tail4
      change NoOverflow [18] s5 0 1 at tail4
      obtain ⟨f,m,_s6,_hs5,hf,hm,hy5,hv5,_tail5⟩ :=
        Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
      exact False.elim (nongrowing_eighteen_zero_one_false f m hf hm hy5 hv5)
    · exact he14
  rw [he14,hen.1] at tail4
  change NoOverflow [18] s5 1 1 at tail4
  obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have hfm : f=18 ∧ m=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
    omega
  have hnil : s6=[] := by cases tail5; rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,he14,hfm.1]

private theorem eleven_fifteen_one_three_nine_eighteen_ng_false (s : List Nat)
    (h : NoOverflow [11,15,1,3,9,18] s 0 0) : False := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=5 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [15,1,3,9,18] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=17 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [1,3,9,18] s2 1 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=10 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [3,9,18] s3 1 0 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=1 ∧ z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [9,18] s4 0 0 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : e=4 ∧ n=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen with ⟨hev,hnv⟩
  rw [hev,hnv] at tail4
  change NoOverflow [18] s5 0 1 at tail4
  obtain ⟨f,m,_s6,_hs5,hf,hm,hy5,hv5,_tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  exact nongrowing_eighteen_zero_one_false f m hf hm hy5 hv5

private theorem five_thirteen_zero_high_sixth_ng_false (s : List Nat)
    (h : NoOverflow [5,13,0,1,14,18] s 0 0) : False := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=2 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [13,0,1,14,18] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=16 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [0,1,14,18] s2 1 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=9 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [1,14,18] s3 1 1 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=10 ∧ z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [14,18] s4 1 0 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : e=6 ∧ n=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen with ⟨hev,hnv⟩
  rw [hev,hnv] at tail4
  change NoOverflow [18] s5 0 1 at tail4
  obtain ⟨f,m,_s6,_hs5,hf,hm,hy5,hv5,_tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  exact nongrowing_eighteen_zero_one_false f m hf hm hy5 hv5

private theorem eleven_fifteen_ten_three_nine_eighteen_ng (s : List Nat)
    (h : NoOverflow [11,15,10,3,9,18] s 0 0) :
    s=[5,17,14,11,4,9] ∨ s=[5,17,14,11,9,8] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=5 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [15,10,3,9,18] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=17 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [10,3,9,18] s2 1 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=14 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [3,9,18] s3 1 1 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=11 ∧ z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [9,18] s4 1 0 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : n=0 ∧ (e=4 ∨ e=9) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen.2 with he4 | he9
  · rw [he4,hen.1] at tail4
    change NoOverflow [18] s5 0 0 at tail4
    obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
    have hfm : f=9 ∧ m=0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
      omega
    have hnil : s6=[] := by cases tail5; rfl
    left
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,he4,hfm.1]
  · rw [he9,hen.1] at tail4
    change NoOverflow [18] s5 1 0 at tail4
    obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
    have hfm : f=8 ∧ m=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
      omega
    have hnil : s6=[] := by cases tail5; rfl
    right
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,he9,hfm.1]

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

private theorem actual_previous_6_prefix (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      wordPrefix (nextColumns (columnSum e K) K) 6=wordPrefix (columnSum d L) 6 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  refine ⟨e,K,he,by omega,by omega,hwidth,hcols,?_⟩
  change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=[columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5]
  rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]

private theorem one_nine_eight_seven_tail_bounds
    (B F : Nat) (s : List Nat) (hB1 : 1≤B) (hB8 : B≤8)
    (h : OverflowTail [9,8,7,7+B,F] s 10 1 1) :
    B≤F+1 ∧ F≤B+10 := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨c,r,s3,_hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨d,z,s4,_hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨e,n,_s5,_hs4,_he,hn,hy4,hv4,_tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail3
  obtain ⟨ha8,hca⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 8 1 a p q (by decide) (by decide) (by decide) ha hp hq hy0 hv0 hy1
  rw [hca,ha8] at hv1
  rw [ha8] at hy1
  obtain ⟨hb9,hcb,_hqp⟩ := growing_equal_balance
    8 p b q r hp hb hq hr hy1 hv1 hy2
  rw [hca,hcb,hb9] at hv2
  rw [hb9] at hy2
  have hy2' : SevenColumn.carry (0+9*q) r=q := by
    simpa only [Nat.zero_add] using hy2
  have hv2' : 7=lowDigit c q+lowDigit (0+9*q) r := by
    simpa only [Nat.zero_add] using hv2
  obtain ⟨hc7,hcc⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      0 7 q c r z (by decide) (by decide) hq hc hr hz hy2' hv2' hy3
  rw [hca,hcb,hcc,hc7] at hv3
  rw [hc7] at hy3
  obtain ⟨hdB,hcd⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      7 B r d z n hB1 hB8 hr hd hz hn hy3 hv3 hy4
  rw [hca,hcb,hcc,hcd,hdB] at hv4
  rw [hdB] at hy4
  exact Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    B z F e n hz hn hy4 hv4

theorem actual_one_nine_eight_seven_tail_bounds
    (t L B F : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hB1 : 1≤B) (hB8 : B≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,9,8,7,7+B,F]) :
    B≤F+1 ∧ F≤B+10 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 6=[1,9,8,7,7+B,F] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 6=wordPrefix (columnSum d L) 6 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
          nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,
            columnSum d L 4,columnSum d L 5]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
      _ = [1,9,8,7,7+B,F] := hp
  have frame := growing_prefix_frame 1 [9,8,7,7+B,F] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 6≤K; omega) hg hip
  exact one_nine_eight_seven_tail_bounds B F _ hB1 hB8 frame.2

private theorem two_eighteen_g_false (p s : List Nat)
    (h : OverflowTail (18::p) s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      2 1 18 a z (by decide) hz hy hv
  omega

private theorem five_seventeen_g_false (p s : List Nat)
    (h : OverflowTail (17::p) s 14 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      5 1 17 a z (by decide) hz hy hv
  omega

private theorem two_eighteen_sixteen_fifteen_one_ng
    (w : Nat) (s : List Nat) (hw : w<2)
    (h : NoOverflow [2,18,16,15,1,9+5*w] s 0 0) :
    s=[1,9,8,7,10,14+2*w] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [18,16,15,1,9+5*w] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=9 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [16,15,1,9+5*w] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=8 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [15,1,9+5*w] s3 0 0 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=7 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [1,9+5*w] s4 0 1 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : e=10 ∧ n=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen with ⟨hev,hnv⟩
  rw [hev,hnv] at tail4
  change NoOverflow [9+5*w] s5 1 1 at tail4
  obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have hfm : f=14+2*w ∧ m=w := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
    rcases (show w=0 ∨ w=1 by omega) with hw0 | hw1
    · rw [hw0] at hv5 ⊢
      omega
    · rw [hw1] at hv5 ⊢
      omega
  have hnil : s6=[] := by cases tail5; rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,hev,hfm.1]

private theorem five_seventeen_four_nine_ng (s : List Nat)
    (h : NoOverflow [5,17,14,11,4,9] s 0 0) :
    s=[2,18,16,15,1,9] ∨ s=[2,18,16,15,1,14] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=2 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [17,14,11,4,9] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=18 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [14,11,4,9] s2 1 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=16 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [11,4,9] s3 1 1 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=15 ∧ z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [4,9] s4 1 0 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : e=1 ∧ n=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen with ⟨hev,hnv⟩
  rw [hev,hnv] at tail4
  change NoOverflow [9] s5 0 1 at tail4
  obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have hfcase : f=9 ∨ f=14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
    omega
  have hnil : s6=[] := by cases tail5; rfl
  rcases hfcase with hf9 | hf14
  · left
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,hev,hf9]
  · right
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,hev,hf14]

private theorem actual_two_eighteen_one_high_sixth_impossible
    (t L w : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hw : w<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,18,16,15,1,9+5*w]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_6_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 6=[2,18,16,15,1,9+5*w] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K = 0 then K else K+1) = L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 6 [2,18,16,15,1,9+5*w] ha hK hzero hip'
    have heprefix := two_eighteen_sixteen_fifteen_one_ng w _ hw rel
    have hbound := actual_one_nine_eight_seven_tail_bounds
      (t-1) K 3 (14+2*w) e (by omega) (by decide) (by decide) he heprefix
    omega
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 2 [18,16,15,1,9+5*w] q K ha
      (by change 6≤K; exact hK) hg hip'
    exact two_eighteen_g_false [16,15,1,9+5*w] _ frame.2

theorem actual_five_seventeen_four_nine_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,17,14,11,4,9]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_6_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 6=[5,17,14,11,4,9] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K = 0 then K else K+1) = L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 6 [5,17,14,11,4,9] ha hK hzero hip'
    rcases five_seventeen_four_nine_ng _ rel with hp9 | hp14
    · exact actual_two_eighteen_one_high_sixth_impossible
        (t-1) K 0 e (by omega) (by decide) he hp9
    · exact actual_two_eighteen_one_high_sixth_impossible
        (t-1) K 1 e (by omega) (by decide) he hp14
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 5 [17,14,11,4,9] q K ha
      (by change 6≤K; exact hK) hg hip'
    exact five_seventeen_g_false [14,11,4,9] _ frame.2

private theorem actual_one_eight_five_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,8,5]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d hL hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 3=[1,8,5] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 3=wordPrefix (columnSum d L) 3 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2]=[columnSum d L 0,columnSum d L 1,columnSum d L 2]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
      _ = [1,8,5] := hp
  have frame := growing_prefix_frame 1 [8,5] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 3≤K; omega) hg hip
  exact one_eight_five_g_false _ frame.2

private theorem actual_two_sixteen_eleven_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,16,11]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_3_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[2,16,11] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K = 0 then K else K+1) = L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [2,16,11] ha hK hzero hip'
    have hp' := two_sixteen_eleven_ng _ rel
    exact actual_one_eight_five_impossible (t-1) K e (by omega) he hp'
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 2 [16,11] q K ha
      (by change 3≤K; exact hK) hg hip'
    exact two_sixteen_g_false [11] _ frame.2

theorem actual_five_thirteen_four_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,13,4]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_3_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[5,13,4] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K = 0 then K else K+1) = L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [5,13,4] ha hK hzero hip'
    have hp' := five_thirteen_four_ng _ rel
    exact actual_two_sixteen_eleven_impossible (t-1) K e (by omega) he hp'
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 5 [13,4] q K ha
      (by change 3≤K; exact hK) hg hip'
    exact five_thirteen_small_g_false 4 [] _ (by decide) frame.2

theorem actual_five_thirteen_zero_high_sixth_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,13,0,1,14,18]) : False := by
  obtain ⟨e,K,he,hK,_ht,_hwidth,_hcols,hip⟩ :=
    actual_previous_6_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 6=[5,13,0,1,14,18] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 6 [5,13,0,1,14,18] ha hK hzero hip'
    exact five_thirteen_zero_high_sixth_ng_false _ rel
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 5 [13,0,1,14,18] q K ha
      (by change 6≤K; exact hK) hg hip'
    exact five_thirteen_small_g_false 0 [1,14,18] _ (by decide) frame.2

def ElevenFifteenTenNongrowingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 7≤K ∧ K=L ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    NoOverflow [11,15,10,3,9,18] (wordPrefix (columnSum e K) 6) 0 0 ∧
    wordPrefix (columnSum e K) 6=[5,17,14,11,9,8]

theorem actual_eleven_six_one_high_sixth_bits
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,6+9*a,1+9*b,3,9,18]) :
    a=1 ∧ b=1 ∧ ElevenFifteenTenNongrowingHistory t L d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hip⟩ :=
    actual_previous_6_prefix t L d hL hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 6=[11,6+9*a,1+9*b,3,9,18] :=
    hip.trans hp
  have hhead : nextColumns q K 0=11 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip'
  have hmode : DecimalDigits.carry q K=0 :=
    Actual196FourteenSourceEighteenZeroReturn.forward_head_gt_ten_nongrowing
      q K hadm (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K = 0 then K else K+1) = L at hwidth
    rw [if_pos hmode] at hwidth
    exact hwidth
  have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 6 [11,6+9*a,1+9*b,3,9,18] hadm hK hmode hip'
  have hab : a=1 ∧ b=1 := by
    rcases (show a=0 ∨ a=1 by omega) with ha0 | ha1
    · rcases (show b=0 ∨ b=1 by omega) with hb0 | hb1
      · have hrel : NoOverflow [11,6,1,3,9,18] (wordPrefix q 6) 0 0 := by
          simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using rel
        have heprefix := eleven_six_one_three_nine_eighteen_ng _ hrel
        exact False.elim (actual_five_thirteen_zero_high_sixth_impossible
          (t-1) K e (by omega) he heprefix)
      · have hrel : NoOverflow [11,6,10,3,9,18] (wordPrefix q 6) 0 0 := by
          simpa only [ha0,hb1,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using rel
        have heprefix := eleven_six_ten_three_nine_eighteen_ng _ hrel
        have hshort := congrArg (fun xs : List Nat => xs.take 3) heprefix
        change wordPrefix q 3=[5,13,4] at hshort
        exact False.elim (actual_five_thirteen_four_impossible (t-1) K e (by omega) he hshort)
    · rcases (show b=0 ∨ b=1 by omega) with hb0 | hb1
      · have hrel : NoOverflow [11,15,1,3,9,18] (wordPrefix q 6) 0 0 := by
          simpa only [ha1,hb0,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] using rel
        exact False.elim (eleven_fifteen_one_three_nine_eighteen_ng_false _ hrel)
      · exact ⟨ha1,hb1⟩
  have hrel : NoOverflow [11,15,10,3,9,18] (wordPrefix q 6) 0 0 := by
    simpa only [hab.1,hab.2,Nat.mul_one,Nat.reduceAdd] using rel
  have heprefixCases := eleven_fifteen_ten_three_nine_eighteen_ng _ hrel
  have heprefix : wordPrefix q 6=[5,17,14,11,9,8] := by
    rcases heprefixCases with hfour | hnine
    · exact False.elim (actual_five_seventeen_four_nine_impossible
        (t-1) K e (by omega) he hfour)
    · exact hnine
  exact ⟨hab.1,hab.2,e,K,he,by omega,hKL,ht,hwidth,hcols,hmode,hrel,heprefix⟩

#print axioms actual_one_nine_eight_seven_tail_bounds
#print axioms actual_five_seventeen_four_nine_impossible
#print axioms actual_five_thirteen_four_impossible
#print axioms actual_five_thirteen_zero_high_sixth_impossible
#print axioms actual_eleven_six_one_high_sixth_bits

end Actual196ElevenSixOneHighSixthBits
