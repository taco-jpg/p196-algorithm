import P196.Actual196OneFourThreeLargeFourthObstruction
import P196.Actual196NineThirteenNineHighSixthEarlier

/-!
The SAME s=0 incoming history is retained. Its two nongrowing sources gain
the exact sixth coefficients3 and13. Their next nongrowing predecessors
are [2,8,7,2,3,11] and[2,8,7,4,13,6], each with a genuine growing predecessor.
The original growing alternative remains unchanged.
-/
namespace Actual196NineThirteenNineZeroSixthEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice
open Actual196OneFourThreeLargeFourthObstruction
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighSixthEarlier
open Actual196FourSixteenFourteenNineHighSixthEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fourth_four_zero_sixth
    (B v : Nat) (hv : v<2)
    (h : NoOverflow [9,13,9,9,14,6+v] [4,16,14,4,7,B] 0 0) : B=3 := by
  obtain ⟨a0,z0,s1,hs0,_ha0,_hz0,_hy0,_hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have ha0 : a0=4 :=
    (congrArg (fun xs : List Nat => xs.getD 0 0) hs0).symm
  have ht0 : s1=[16,14,4,7,B] :=
    (congrArg List.tail hs0).symm
  rw [ha0,ht0] at tail0
  change NoOverflow [13,9,9,14,6+v] [16,14,4,7,B] 0 z0 at tail0
  obtain ⟨a1,z1,s2,hs1,_ha1,_hz1,_hy1,_hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have ha1 : a1=16 :=
    (congrArg (fun xs : List Nat => xs.getD 0 0) hs1).symm
  have ht1 : s2=[14,4,7,B] :=
    (congrArg List.tail hs1).symm
  rw [ha1,ht1] at tail1
  change NoOverflow [9,9,14,6+v] [14,4,7,B] 1 z1 at tail1
  obtain ⟨a2,z2,s3,hs2,_ha2,_hz2,_hy2,_hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have ha2 : a2=14 :=
    (congrArg (fun xs : List Nat => xs.getD 0 0) hs2).symm
  have ht2 : s3=[4,7,B] :=
    (congrArg List.tail hs2).symm
  rw [ha2,ht2] at tail2
  change NoOverflow [9,14,6+v] [4,7,B] 1 z2 at tail2
  obtain ⟨a3,z3,s4,hs3,_ha3,_hz3,_hy3,_hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have ha3 : a3=4 :=
    (congrArg (fun xs : List Nat => xs.getD 0 0) hs3).symm
  have ht3 : s4=[7,B] :=
    (congrArg List.tail hs3).symm
  rw [ha3,ht3] at tail3
  change NoOverflow [14,6+v] [7,B] 0 z3 at tail3
  obtain ⟨a4,z4,s5,hs4,_ha4,hz4,_hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have ha4 : a4=7 :=
    (congrArg (fun xs : List Nat => xs.getD 0 0) hs4).symm
  have ht4 : s5=[B] :=
    (congrArg List.tail hs4).symm
  rw [ha4] at hv4
  have hzlast : z4=0 := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hv4
    omega
  rw [ha4,ht4,hzlast] at tail4
  change NoOverflow [6+v] [B] 0 0 at tail4
  obtain ⟨a,m,_r,hs5,_ha5,hm,hy5,hv5,_tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have haB : a=B := (congrArg (fun xs : List Nat => xs.getD 0 0) hs5).symm
  rw [haB] at hy5 hv5
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
  have hsmall : B+m<10 := by omega
  have hBsmall : B<10 := by omega
  rw [Nat.mod_eq_of_lt hBsmall,Nat.mod_eq_of_lt hsmall] at hv5
  omega

private theorem fourth_nine_zero_sixth
    (B v : Nat) (hv : v<2)
    (h : NoOverflow [9,13,9,9,14,6+v] [4,16,14,9,6,B] 0 0) : B=13 := by
  obtain ⟨a0,z0,s1,hs0,_ha0,_hz0,_hy0,_hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have ha0 : a0=4 :=
    (congrArg (fun xs : List Nat => xs.getD 0 0) hs0).symm
  have ht0 : s1=[16,14,9,6,B] :=
    (congrArg List.tail hs0).symm
  rw [ha0,ht0] at tail0
  change NoOverflow [13,9,9,14,6+v] [16,14,9,6,B] 0 z0 at tail0
  obtain ⟨a1,z1,s2,hs1,_ha1,_hz1,_hy1,_hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have ha1 : a1=16 :=
    (congrArg (fun xs : List Nat => xs.getD 0 0) hs1).symm
  have ht1 : s2=[14,9,6,B] :=
    (congrArg List.tail hs1).symm
  rw [ha1,ht1] at tail1
  change NoOverflow [9,9,14,6+v] [14,9,6,B] 1 z1 at tail1
  obtain ⟨a2,z2,s3,hs2,_ha2,_hz2,_hy2,_hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have ha2 : a2=14 :=
    (congrArg (fun xs : List Nat => xs.getD 0 0) hs2).symm
  have ht2 : s3=[9,6,B] :=
    (congrArg List.tail hs2).symm
  rw [ha2,ht2] at tail2
  change NoOverflow [9,14,6+v] [9,6,B] 1 z2 at tail2
  obtain ⟨a3,z3,s4,hs3,_ha3,_hz3,_hy3,_hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have ha3 : a3=9 :=
    (congrArg (fun xs : List Nat => xs.getD 0 0) hs3).symm
  have ht3 : s4=[6,B] :=
    (congrArg List.tail hs3).symm
  rw [ha3,ht3] at tail3
  change NoOverflow [14,6+v] [6,B] 1 z3 at tail3
  obtain ⟨a4,z4,s5,hs4,_ha4,hz4,_hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have ha4 : a4=6 :=
    (congrArg (fun xs : List Nat => xs.getD 0 0) hs4).symm
  have ht4 : s5=[B] :=
    (congrArg List.tail hs4).symm
  rw [ha4] at hv4
  have hzlast : z4=1 := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hv4
    omega
  rw [ha4,ht4,hzlast] at tail4
  change NoOverflow [6+v] [B] 0 1 at tail4
  obtain ⟨a,m,_r,hs5,_ha5,hm,hy5,hv5,_tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have haB : a=B := (congrArg (fun xs : List Nat => xs.getD 0 0) hs5).symm
  rw [haB] at hy5 hv5
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
  have hlarge : 10≤B := by
    by_cases hsmall : B≤9
    · have hB9 : B=9 := by omega
      have hm1 : m=1 := by omega
      rw [hB9,hm1] at hv5
      simp only [Nat.reduceAdd,Nat.reduceMod] at hv5
      omega
    · omega
  have hmod0 : B%10=B-10 := by omega
  have hmodm : (B+m)%10=B+m-10 := by omega
  rw [hmod0,hmodm] at hv5
  omega


private theorem four_sixteen_fourteen_ng_tail
    (p s : List Nat) (h : NoOverflow (4::16::14::p) s 0 0) :
    ∃ r, s=[2,8,7]++r ∧ NoOverflow p r 0 0 := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hav0 : a0=2 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hav0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow (16::14::p) s1 0 0 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hav1 : a1=8 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hav1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow (14::p) s2 0 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hav2 : a2=7 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hav2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow p s3 0 0 at tail2
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,heq0,heq1,heq2] <;> rfl

private theorem four_sixteen_fourteen_four_sixth_source
    (s : List Nat) (h : NoOverflow [4,16,14,4,7,3] s 0 0) :
    s=[2,8,7,2,3,11] := by
  obtain ⟨r,hs,hrest⟩ := four_sixteen_fourteen_ng_tail [4,7,3] s h
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons hrest
  have hav0 : a0=2 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hav0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow [7,3] s1 0 0 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hav1 : a1=3 ∧ z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hav1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow [3] s2 0 1 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hav2 : a2=11 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hav2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow [] s3 1 1 at tail2
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs,hs0,hs1,hs2,hnil,heq0,heq1,heq2] <;> rfl

private theorem four_sixteen_fourteen_nine_sixth_source
    (s : List Nat) (h : NoOverflow [4,16,14,9,6,13] s 0 0) :
    s=[2,8,7,4,13,6] := by
  obtain ⟨r,hs,hrest⟩ := four_sixteen_fourteen_ng_tail [9,6,13] s h
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons hrest
  have hav0 : a0=4 ∧ z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hav0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow [6,13] s1 0 1 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hav1 : a1=13 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hav1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow [13] s2 1 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hav2 : a2=6 ∧ z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hav2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow [] s3 0 0 at tail2
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs,hs0,hs1,hs2,hnil,heq0,heq1,heq2] <;> rfl

private theorem two_eight_seven_small_ng_source
    (w : Nat) (s : List Nat) (hw : w<2)
    (h : NoOverflow [2,8,7,2+2*w] s 0 0) :
    s=[1,4,3,11+w] := by
  obtain ⟨a0,z0,s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hav0 : a0=1 ∧ z0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hav0 with ⟨heq0,hrev0⟩
  rw [heq0,hrev0] at tail0
  change NoOverflow [8,7,2+2*w] s1 0 0 at tail0
  obtain ⟨a1,z1,s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hav1 : a1=4 ∧ z1=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hav1 with ⟨heq1,hrev1⟩
  rw [heq1,hrev1] at tail1
  change NoOverflow [7,2+2*w] s2 0 0 at tail1
  obtain ⟨a2,z2,s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hav2 : a2=3 ∧ z2=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hav2 with ⟨heq2,hrev2⟩
  rw [heq2,hrev2] at tail2
  change NoOverflow [2+2*w] s3 0 1 at tail2
  obtain ⟨a,z,r,hs3,ha,hz,hy,hv,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have heq : a=11+w := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
    have hlarge : 10≤a := by
      by_cases hsmall : a≤9
      · have ha9 : a=9 := by omega
        have hz1 : z=1 := by omega
        rw [ha9,hz1] at hv
        simp only [Nat.reduceAdd,Nat.reduceMod] at hv
        omega
      · omega
    have hmod0 : a%10=a-10 := by omega
    have hmodz : (a+z)%10=a+z-10 := by omega
    rw [hmod0,hmodz] at hv
    omega
  have hnil : r=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,heq0,heq1,heq2,heq]

private theorem four_sixteen_growing_false
    (p s : List Nat) (h : OverflowTail (16::p) s 13 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      4 1 16 a z (by decide) hz hy hv
  omega

theorem actual_two_eight_seven_small_fourth_growing_predecessor
    (t L w : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hw : w<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,8,7,2+2*w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ t-1<t ∧
      K+1=L ∧ nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by
    change nextWidth q K=L at hwidth
    omega
  have hip : wordPrefix (nextColumns q K) 4=[2,8,7,2+2*w] := by
    calc
      wordPrefix (nextColumns q K) 4=wordPrefix (columnSum d L) 4 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3]=[columnSum d L 0,columnSum d L 1,
          columnSum d L 2,columnSum d L 3]
        rw [hcols 0 (by omega),hcols 1 (by omega),
          hcols 2 (by omega),hcols 3 (by omega)]
      _ = [2,8,7,2+2*w] := hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 4 [2,8,7,2+2*w] ha (by omega) hzero hip
    have hpre := two_eight_seven_small_ng_source w _ hw rel
    exact False.elim (actual_one_four_three_large_fourth_impossible
      (t-1) K (11+w) e (by omega) (by omega) he hpre)
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_neg hzero] at hwidth
      exact hwidth
    exact ⟨e,K,he,hK,by omega,hKL,hwidth,hcols,hg⟩


def FourSixteenFourteenZeroSixthEarlierHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ c K e H,
    Canonical (orbit 196 (t-1)) c K ∧ K=L ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum c K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum c K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum c K) K=0 ∧
    ((wordPrefix (columnSum d L) 6=[4,16,14,4,7,3] ∧
      wordPrefix (columnSum c K) 6=[2,8,7,2,3,11]) ∨
     (wordPrefix (columnSum d L) 6=[4,16,14,9,6,13] ∧
      wordPrefix (columnSum c K) 6=[2,8,7,4,13,6])) ∧
    Canonical (orbit 196 (t-2)) e H ∧ 5≤H ∧ t-2<t-1 ∧
    H+1=K ∧ nextWidth (columnSum e H) H=K ∧
    (∀ i, i<K → nextColumns (columnSum e H) H i=columnSum c K i) ∧
    DecimalDigits.carry (columnSum e H) H=1

theorem actual_four_sixteen_fourteen_zero_sixth_earlier
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,16,14,4,7,3] ∨
      wordPrefix (columnSum d L) 6=[4,16,14,9,6,13]) :
    FourSixteenFourteenZeroSixthEarlierHistory t L d := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨c,K,hc,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum c K
  have ha : Admissible K q := canonical_admissible _ _ _ hc
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by
    change nextWidth q K=L at hwidth
    omega
  have hip : wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 6 (wordPrefix (columnSum d L) 6) ha (by omega) hzero hip
    rcases hp with hp4 | hp9
    · rw [hp4] at rel
      have hprefix := four_sixteen_fourteen_four_sixth_source _ rel
      have hprefix4 := congrArg (fun xs : List Nat => xs.take 4) hprefix
      change wordPrefix q 4=[2,8,7,2+2*0] at hprefix4
      obtain ⟨e,H,he,hH,htE,hHK,hewidth,hecols,hemode⟩ :=
        actual_two_eight_seven_small_fourth_growing_predecessor
          (t-1) K 0 c (by omega) (by decide) hc hprefix4
      have he' : Canonical (orbit 196 (t-2)) e H := by
        simpa only [Nat.sub_sub,Nat.reduceAdd] using he
      refine ⟨c,K,e,H,hc,hKL,by omega,by omega,hwidth,hcols,hzero,
        ?_,he',hH,by omega,hHK,hewidth,hecols,hemode⟩
      exact Or.inl ⟨hp4,hprefix⟩
    · rw [hp9] at rel
      have hprefix := four_sixteen_fourteen_nine_sixth_source _ rel
      have hprefix4 := congrArg (fun xs : List Nat => xs.take 4) hprefix
      change wordPrefix q 4=[2,8,7,2+2*1] at hprefix4
      obtain ⟨e,H,he,hH,htE,hHK,hewidth,hecols,hemode⟩ :=
        actual_two_eight_seven_small_fourth_growing_predecessor
          (t-1) K 1 c (by omega) (by decide) hc hprefix4
      have he' : Canonical (orbit 196 (t-2)) e H := by
        simpa only [Nat.sub_sub,Nat.reduceAdd] using he
      refine ⟨c,K,e,H,hc,hKL,by omega,by omega,hwidth,hcols,hzero,
        ?_,he',hH,by omega,hHK,hewidth,hecols,hemode⟩
      exact Or.inr ⟨hp9,hprefix⟩
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hd2 : wordPrefix (columnSum d L) 2=[4,16] := by
      rcases hp with hp4 | hp9
      · exact congrArg (fun xs : List Nat => xs.take 2) hp4
      · exact congrArg (fun xs : List Nat => xs.take 2) hp9
    have hip2 := congrArg (fun xs : List Nat => xs.take 2) hip
    change wordPrefix (nextColumns q K) 2=wordPrefix (columnSum d L) 2 at hip2
    rw [hd2] at hip2
    have frame := growing_prefix_frame 4 [16] q K ha
      (by change 2≤K; omega) hg hip2
    exact False.elim (four_sixteen_growing_false [] _ frame.2)

private theorem prefix_six_of_five
    (q : Nat → Nat) (a b c d e : Nat)
    (hp : wordPrefix q 5=[a,b,c,d,e]) :
    wordPrefix q 6=[a,b,c,d,e,q 5] := by
  have h0 : q 0=a := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : q 1=b := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : q 2=c := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 : q 3=d := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 : q 4=e := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  change [q 0,q 1,q 2,q 3,q 4,q 5]=_
  rw [h0,h1,h2,h3,h4]

def NineThirteenNineZeroSixthEarlierHistory
    (t L v s : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      (wordPrefix (columnSum e K) 5=[4,16,14,4,7] ∨
       wordPrefix (columnSum e K) 5=[4,16,14,9,6])) ∨
     (K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      s=0 ∧ NineThirteenNineGrowingFrame K v (columnSum e K))) ∧
    (s=1 → K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 5=[4,16,14,9,6]) ∧
    (s=1 →
      wordPrefix (columnSum e K) 6=[4,16,14,9,6,17+v] ∧
      DecimalDigits.carry (columnSum e K) 6=1 ∧
      DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-6)+v=1 ∧
      FourSixteenNineHighSixthEarlierHistory (t-1) K v e) ∧
    (s=0 → DecimalDigits.carry (columnSum e K) K=0 →
      (wordPrefix (columnSum e K) 6=[4,16,14,4,7,3] ∨
       wordPrefix (columnSum e K) 6=[4,16,14,9,6,13]) ∧
      FourSixteenFourteenZeroSixthEarlierHistory (t-1) K e)

theorem refine_nine_thirteen_nine_zero_sixth_earlier
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s])
    (old : NineThirteenNineHighSixthEarlierHistory t L v s d) :
    NineThirteenNineZeroSixthEarlierHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh,hports⟩ := old
  refine ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh,hports,?_⟩
  intro hs0 hzero
  have hprefix5 : wordPrefix (columnSum e K) 5=[4,16,14,4,7] ∨
      wordPrefix (columnSum e K) 5=[4,16,14,9,6] := by
    rcases hmodes with hng | hg
    · exact hng.2.2
    · have hmode := hg.2.1
      omega
  have hip : wordPrefix (nextColumns (columnSum e K) K) 6=
      [9,13,9,9,14,6+v] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 6=
          wordPrefix (columnSum d L) 6 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
          nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,
            columnSum d L 3,columnSum d L 4,columnSum d L 5]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
      _ = [9,13,9,9,14,6+v] := by
        simpa only [hs0,Nat.mul_zero,Nat.add_zero] using hp
  have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum e K) K 6 [9,13,9,9,14,6+v]
      (canonical_admissible _ _ _ he) hK hzero hip
  have hprefix6 : wordPrefix (columnSum e K) 6=[4,16,14,4,7,3] ∨
      wordPrefix (columnSum e K) 6=[4,16,14,9,6,13] := by
    rcases hprefix5 with hfour | hnine
    · have hext := prefix_six_of_five (columnSum e K) 4 16 14 4 7 hfour
      rw [hext] at rel
      have hvalue := fourth_four_zero_sixth (columnSum e K 5) v hv rel
      rw [hvalue] at hext
      exact Or.inl hext
    · have hext := prefix_six_of_five (columnSum e K) 4 16 14 9 6 hnine
      rw [hext] at rel
      have hvalue := fourth_nine_zero_sixth (columnSum e K 5) v hv rel
      rw [hvalue] at hext
      exact Or.inr hext
  exact ⟨hprefix6,actual_four_sixteen_fourteen_zero_sixth_earlier
    (t-1) K e hK he hprefix6⟩

theorem nine_thirteen_nine_zero_sixth_earlier_preserves
    (t L v s : Nat) (d : Nat → Nat)
    (old : NineThirteenNineZeroSixthEarlierHistory t L v s d) :
    NineThirteenNineHighSixthEarlierHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh,hports,_zero⟩ := old
  exact ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh,hports⟩

theorem actual_nine_thirteen_nine_zero_sixth_earlier
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) :
    NineThirteenNineZeroSixthEarlierHistory t L v s d :=
  refine_nine_thirteen_nine_zero_sixth_earlier t L v s d hL hv hp
    (actual_nine_thirteen_nine_high_sixth_earlier t L v s d hL hv hs hd hp)

#print axioms actual_two_eight_seven_small_fourth_growing_predecessor
#print axioms actual_four_sixteen_fourteen_zero_sixth_earlier
#print axioms refine_nine_thirteen_nine_zero_sixth_earlier
#print axioms nine_thirteen_nine_zero_sixth_earlier_preserves
#print axioms actual_nine_thirteen_nine_zero_sixth_earlier

end Actual196NineThirteenNineZeroSixthEarlier
