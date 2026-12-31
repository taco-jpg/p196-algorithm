import P196.Actual196ElevenSixOneHighSixthBits

/-!
Actual small-third obstructions used by the surviving s=0 ancestry.
The exact predecessor scaffolding is attributed to
Actual196ElevenSixOneHighSixthBits; it has no new arithmetic credit.
The new cases retain the source-nine predecessor of [5,13,0].
-/
namespace Actual196FiveThirteenZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

private theorem one_eight_four_g_false (s : List Nat)
    (h : OverflowTail [8,4] s 10 1 1) : False := by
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
      7 p 4 b q hp hq hy1 hv1
  omega

private theorem two_sixteen_nine_ng (s : List Nat)
    (h : NoOverflow [2,16,9] s 0 0) : s=[1,8,4] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [16,9] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=8 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [9] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=4 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [] s3 0 1 at tail2
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,hav,hbv,hcv]

private theorem five_thirteen_zero_ng (s : List Nat)
    (h : NoOverflow [5,13,0] s 0 0) : s=[2,16,9] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=2 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [13,0] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=16 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [0] s2 1 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=9 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [] s3 1 1 at tail2
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,hav,hbv,hcv]

theorem actual_one_eight_four_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,8,4]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d hL hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 3=[1,8,4] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 3=wordPrefix (columnSum d L) 3 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2]=[columnSum d L 0,columnSum d L 1,columnSum d L 2]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
      _ = [1,8,4] := hp
  have frame := growing_prefix_frame 1 [8,4] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 3≤K; omega) hg hip
  exact one_eight_four_g_false _ frame.2

theorem actual_two_sixteen_nine_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,16,9]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_3_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[2,16,9] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K = 0 then K else K+1) = L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [2,16,9] ha hK hzero hip'
    have hp' := two_sixteen_nine_ng _ rel
    exact actual_one_eight_four_impossible (t-1) K e (by omega) he hp'
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 2 [16,9] q K ha
      (by change 3≤K; exact hK) hg hip'
    exact two_sixteen_g_false [9] _ frame.2

theorem actual_five_thirteen_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,13,0]) : False := by
  obtain ⟨e,K,he,hK,_ht,hwidth,_hcols,hip⟩ :=
    actual_previous_3_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 3=[5,13,0] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K = 0 then K else K+1) = L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 3 [5,13,0] ha hK hzero hip'
    have hp' := five_thirteen_zero_ng _ rel
    exact actual_two_sixteen_nine_impossible (t-1) K e (by omega) he hp'
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 5 [13,0] q K ha
      (by change 3≤K; exact hK) hg hip'
    exact five_thirteen_small_g_false 0 [] _ (by decide) frame.2

#print axioms actual_one_eight_four_impossible
#print axioms actual_two_sixteen_nine_impossible
#print axioms actual_five_thirteen_zero_impossible

end Actual196FiveThirteenZeroObstruction
