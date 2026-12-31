import P196.Actual196FiveThirteenZeroObstruction
import P196.Actual196OneNineEightSevenLargeFifthObstruction

/-!
Four-column actual obstruction for the second s=0 nongrowing branch.
All four bit combinations keep their SAME genuine predecessor.
The coefficient-nine route through [1,9,7,5] is retained and contradicted
by its next delayed emission. No inverse table is evaluated.
The four generic predecessor/bound scaffolds are exact attributed copies.
-/
namespace Actual196ElevenSixOneThreeObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

private theorem actual_previous_5_prefix (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      wordPrefix (nextColumns (columnSum e K) K) 5=wordPrefix (columnSum d L) 5 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  refine ⟨e,K,he,by omega,by omega,hwidth,hcols,?_⟩
  change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
    nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
    nextColumns (columnSum e K) K 4]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
  rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
    hcols 3 (by omega),hcols 4 (by omega)]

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

private theorem one_nine_seven_five_g_false (s : List Nat)
    (h : OverflowTail [9,7,5] s 10 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨c,r,_s3,_hs2,_hc,hr,hy2,hv2,_tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨haa,hca⟩ := growing_source_balance
    1 8 1 a p q (by decide) (by decide) (by decide)
    ha hp hq hy0 hv0 hy1
  rw [hca,haa] at hv1
  have hp1 : p=1 := by
    by_cases hp0 : p=0
    · rw [hp0] at hv1
      simp only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero] at hv1
      have hsmall : 8+q<10 := by omega
      rw [Nat.mod_eq_of_lt hsmall] at hv1
      omega
    · omega
  have hb9q0 : b=9 ∧ q=0 := by
    rw [hp1] at hv1
    simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd] at hv1
    have hsmall : 17+q<20 := by omega
    have hmod : (17+q)%10=7+q := by omega
    rw [hmod] at hv1
    omega
  rcases hb9q0 with ⟨hb9,hq0⟩
  rw [hb9,hq0] at hy2
  have hr0 : r=0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hca,hp1,hb9,hr0] at hv2
  change 5=lowDigit c 1+9 at hv2
  omega

private theorem two_eighteen_fourteen_ten_ng (s : List Nat)
    (h : NoOverflow [2,18,14,10] s 0 0) : s=[1,9,7,5] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=1 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow [18,14,10] s1 0 0 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=9 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow [14,10] s2 0 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=7 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow [10] s3 0 0 at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hpair3 : a3=5 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨heq3,hrev3⟩
  rw [heq3,hrev3] at tail3
  change NoOverflow [] s4 0 0 at tail3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,heq0,heq1,heq2,heq3]

private theorem five_seventeen_ten_one_ng (s : List Nat)
    (h : NoOverflow [5,17,10,1] s 0 0) : s=[2,18,14,10] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=2 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow [17,10,1] s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=18 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow [10,1] s2 1 1 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=14 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow [1] s3 1 1 at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hpair3 : a3=10 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨heq3,hrev3⟩
  rw [heq3,hrev3] at tail3
  change NoOverflow [] s4 1 0 at tail3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,heq0,heq1,heq2,heq3]

private theorem two_eighteen_sixteen_fifteen_ng_tail (p s : List Nat)
    (h : NoOverflow (2::18::16::15::p) s 0 0) :
    ∃ r, s=[1,9,8,7]++r ∧ NoOverflow p r 0 1 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=1 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (18::16::15::p) s1 0 0 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=9 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (16::15::p) s2 0 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=8 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow (15::p) s3 0 0 at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hpair3 : a3=7 ∧ z3=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨heq3,hrev3⟩
  rw [heq3,hrev3] at tail3
  change NoOverflow p s4 0 1 at tail3
  refine ⟨s4,?_,tail3⟩
  rw [hs0,hs1,hs2,hs3,heq0,heq1,heq2,heq3]
  rfl

private theorem five_seventeen_fourteen_eleven_ng_tail (p s : List Nat)
    (h : NoOverflow (5::17::14::11::p) s 0 0) :
    ∃ r, s=[2,18,16,15]++r ∧ NoOverflow p r 1 0 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=2 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (17::14::11::p) s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=18 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (14::11::p) s2 1 1 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=16 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow (11::p) s3 1 1 at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hpair3 : a3=15 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨heq3,hrev3⟩
  rw [heq3,hrev3] at tail3
  change NoOverflow p s4 1 0 at tail3
  refine ⟨s4,?_,tail3⟩
  rw [hs0,hs1,hs2,hs3,heq0,heq1,heq2,heq3]
  rfl

private theorem eleven_six_one_three_ng (s : List Nat)
    (h : NoOverflow [11,6,1,3] s 0 0) : s=[5,13,0,1] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=5 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow [6,1,3] s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=13 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow [1,3] s2 1 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=0 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow [3] s3 0 0 at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hpair3 : a3=1 ∧ z3=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨heq3,hrev3⟩
  rw [heq3,hrev3] at tail3
  change NoOverflow [] s4 0 1 at tail3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,heq0,heq1,heq2,heq3]

private theorem eleven_six_ten_three_ng (s : List Nat)
    (h : NoOverflow [11,6,10,3] s 0 0) : s=[5,13,4,11] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=5 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow [6,10,3] s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=13 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow [10,3] s2 1 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=4 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow [3] s3 0 1 at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hpair3 : a3=11 ∧ z3=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨heq3,hrev3⟩
  rw [heq3,hrev3] at tail3
  change NoOverflow [] s4 1 1 at tail3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,heq0,heq1,heq2,heq3]

private theorem eleven_fifteen_one_three_ng (s : List Nat)
    (h : NoOverflow [11,15,1,3] s 0 0) : s=[5,17,10,1] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=5 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow [15,1,3] s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=17 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow [1,3] s2 1 1 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=10 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow [3] s3 1 0 at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hpair3 : a3=1 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨heq3,hrev3⟩
  rw [heq3,hrev3] at tail3
  change NoOverflow [] s4 0 0 at tail3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,heq0,heq1,heq2,heq3]

private theorem eleven_fifteen_ten_three_ng (s : List Nat)
    (h : NoOverflow [11,15,10,3] s 0 0) : s=[5,17,14,11] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hpair0 : a0=5 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hpair0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow [15,10,3] s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hpair1 : a1=17 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hpair1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow [10,3] s2 1 1 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hpair2 : a2=14 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hpair2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow [3] s3 1 1 at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hpair3 : a3=11 ∧ z3=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hpair3 with ⟨heq3,hrev3⟩
  rw [heq3,hrev3] at tail3
  change NoOverflow [] s4 1 0 at tail3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,heq0,heq1,heq2,heq3]

private theorem two_eighteen_sixteen_fifteen_small_source
    (B : Nat) (s : List Nat) (hB : B≤9)
    (h : NoOverflow [2,18,16,15,B] s 0 0) :
    ∃ F, 9≤F ∧ F≤14 ∧ s=[1,9,8,7,F] := by
  obtain ⟨r,hs,htail⟩ := two_eighteen_sixteen_fifteen_ng_tail [B] s h
  obtain ⟨a,z,r1,hs4,ha,hz,hy,hv,tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons htail
  have hbounds : 9≤a ∧ a≤14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
    have ha9 : 9≤a := by omega
    by_cases hnine : a=9
    · omega
    · have ha10 : 10≤a := by omega
      have hm0 : a%10=a-10 := by omega
      have hmz : (a+z)%10=a+z-10 := by omega
      rw [hm0,hmz] at hv
      omega
  have hnil : r1=[] := by cases tail; rfl
  refine ⟨a,hbounds.1,hbounds.2,?_⟩
  rw [hs,hs4,hnil]
  rfl

private theorem five_seventeen_fourteen_eleven_fifth_source
    (B : Nat) (s : List Nat)
    (h : NoOverflow [5,17,14,11,B] s 0 0) :
    ∃ F, F≤9 ∧ s=[2,18,16,15,F] := by
  obtain ⟨r,hs,htail⟩ := five_seventeen_fourteen_eleven_ng_tail [B] s h
  obtain ⟨a,z,r1,hs4,_ha,_hz,hy,_hv,tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons htail
  have ha9 : a≤9 := by
    simp only [SevenColumn.carry] at hy
    omega
  have hnil : r1=[] := by cases tail; rfl
  refine ⟨a,ha9,?_⟩
  rw [hs,hs4,hnil]
  rfl

theorem actual_one_nine_seven_five_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,9,7,5]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hKL : K+1=L := by
    change (if DecimalDigits.carry (columnSum e K) K=0 then K else K+1)=L at hwidth
    rw [if_neg (by omega)] at hwidth
    exact hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 4=[1,9,7,5] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 4=wordPrefix (columnSum d L) 4 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega)]
      _ = [1,9,7,5] := hp
  have frame := growing_prefix_frame 1 [9,7,5] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 4≤K; omega) hg hip
  exact one_nine_seven_five_g_false _ frame.2

private theorem actual_two_eighteen_fourteen_ten_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,18,14,10]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_4_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 4=[2,18,14,10] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 4 [2,18,14,10] ha hK hzero hip'
    have hpre := two_eighteen_fourteen_ten_ng _ rel
    exact actual_one_nine_seven_five_impossible (t-1) K e (by omega) he hpre
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 2 [18,14,10] q K ha
      (by change 4≤K; exact hK) hg hip'
    exact two_eighteen_g_false [14,10] _ frame.2

theorem actual_five_seventeen_ten_one_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,17,10,1]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_4_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 4=[5,17,10,1] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 4 [5,17,10,1] ha hK hzero hip'
    have hpre := five_seventeen_ten_one_ng _ rel
    exact actual_two_eighteen_fourteen_ten_impossible (t-1) K e (by omega) he hpre
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 5 [17,10,1] q K ha
      (by change 4≤K; exact hK) hg hip'
    exact five_seventeen_g_false [10,1] _ frame.2

private theorem actual_two_eighteen_sixteen_fifteen_small_impossible
    (t L B : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hB : B≤9) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,18,16,15,B]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_5_prefix t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 5=[2,18,16,15,B] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 5 [2,18,16,15,B] ha hK hzero hip'
    obtain ⟨F,hF9,hF14,hpre⟩ := two_eighteen_sixteen_fifteen_small_source B _ hB rel
    have hFeq : 7+(F-7)=F := by omega
    have hpre' : wordPrefix q 5=[1,9,8,7,7+(F-7)] := by
      rw [hFeq]
      exact hpre
    exact Actual196OneNineEightSevenLargeFifthObstruction.actual_one_nine_eight_seven_large_fifth_impossible
      (t-1) K (F-7) e (by omega) (by omega) (by omega) he hpre'
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 2 [18,16,15,B] q K ha
      (by change 5≤K; exact hK) hg hip'
    exact two_eighteen_g_false [16,15,B] _ frame.2

theorem actual_five_seventeen_fourteen_eleven_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,17,14,11]) : False := by
  have h0 : columnSum d L 0=5 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=17 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : columnSum d L 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 : columnSum d L 3=11 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hp5 : wordPrefix (columnSum d L) 5=[5,17,14,11,columnSum d L 4] := by
    change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4]=_
    rw [h0,h1,h2,h3]
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_5_prefix t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 5=[5,17,14,11,columnSum d L 4] :=
    hip.trans hp5
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 5 [5,17,14,11,columnSum d L 4] ha hK hzero hip'
    obtain ⟨F,hF,hpre⟩ := five_seventeen_fourteen_eleven_fifth_source _ _ rel
    exact actual_two_eighteen_sixteen_fifteen_small_impossible
      (t-1) K F e (by omega) hF he hpre
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 5 [17,14,11,columnSum d L 4] q K ha
      (by change 5≤K; exact hK) hg hip'
    exact five_seventeen_g_false [14,11,columnSum d L 4] _ frame.2

theorem actual_eleven_six_one_three_impossible
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[11,6+9*a,1+9*b,3]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_4_prefix t L d (by omega) hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 4=[11,6+9*a,1+9*b,3] := hip.trans hp
  have hhead : nextColumns q K 0=11 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip'
  have hzero := Actual196FourteenSourceEighteenZeroReturn.forward_head_gt_ten_nongrowing
    q K hadm (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
    rw [if_pos hzero] at hwidth
    exact hwidth
  have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 4 [11,6+9*a,1+9*b,3] hadm hK hzero hip'
  have ha01 : a=0 ∨ a=1 := by omega
  have hb01 : b=0 ∨ b=1 := by omega
  rcases ha01 with ha0 | ha1
  · subst a
    rcases hb01 with hb0 | hb1
    · subst b
      change NoOverflow [11,6,1,3] (wordPrefix q 4) 0 0 at rel
      have hpre := eleven_six_one_three_ng _ rel
      have hpre3 := congrArg (fun xs : List Nat => xs.take 3) hpre
      change wordPrefix q 3=[5,13,0] at hpre3
      exact Actual196FiveThirteenZeroObstruction.actual_five_thirteen_zero_impossible
        (t-1) K e (by omega) he hpre3
    · subst b
      change NoOverflow [11,6,10,3] (wordPrefix q 4) 0 0 at rel
      have hpre := eleven_six_ten_three_ng _ rel
      have hpre3 := congrArg (fun xs : List Nat => xs.take 3) hpre
      change wordPrefix q 3=[5,13,4] at hpre3
      exact Actual196ElevenSixOneHighSixthBits.actual_five_thirteen_four_impossible
        (t-1) K e (by omega) he hpre3
  · subst a
    rcases hb01 with hb0 | hb1
    · subst b
      change NoOverflow [11,15,1,3] (wordPrefix q 4) 0 0 at rel
      exact actual_five_seventeen_ten_one_impossible
        (t-1) K e (by omega) he (eleven_fifteen_one_three_ng _ rel)
    · subst b
      change NoOverflow [11,15,10,3] (wordPrefix q 4) 0 0 at rel
      exact actual_five_seventeen_fourteen_eleven_impossible
        (t-1) K e (by omega) he (eleven_fifteen_ten_three_ng _ rel)

#print axioms actual_one_nine_seven_five_impossible
#print axioms actual_five_seventeen_ten_one_impossible
#print axioms actual_five_seventeen_fourteen_eleven_impossible
#print axioms actual_eleven_six_one_three_impossible

end Actual196ElevenSixOneThreeObstruction
