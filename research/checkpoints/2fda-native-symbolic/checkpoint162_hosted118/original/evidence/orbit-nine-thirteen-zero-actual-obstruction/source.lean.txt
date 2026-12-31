import Lean
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196C2BOneJZeroFirstGrowingNinePort
import P196.GrowingZeroReverseNineTailObstruction

/-!
An actual obstruction for [9,13,0], with its SAME incoming witnesses.
Three forced nongrowing steps lead to [1,4,2] with reverse-three zero.
Its genuine growing source has previous column nine, lower-three one,
and reverse-three zero; the accepted complete-word obstruction applies.
No inverse table or new finite predecessor certificate is used.
-/
namespace Actual196NineThirteenZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "nineThirteenAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingNinePort
    (`Actual196C2BOneJZeroFirstGrowingNinePort ++ n.getId)))

private theorem nine_thirteen_zero_ng (s : List Nat)
    (h : NoOverflow [9,13,0] s 0 0) : s=[4,16,9] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=4 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨ha4,hp1⟩
  rw [ha4,hp1] at tail0
  change NoOverflow [13,0] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=16 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hb16,hq1⟩
  rw [hb16,hq1] at tail1
  change NoOverflow [0] s2 1 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=9 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases hcr with ⟨hc9,_hr1⟩
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,ha4,hb16,hc9]

private theorem four_sixteen_nine_ng (s : List Nat)
    (h : NoOverflow [4,16,9] s 0 0) : s=[2,8,4] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=2 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨ha2,hp0⟩
  rw [ha2,hp0] at tail0
  change NoOverflow [16,9] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=8 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hb8,hq0⟩
  rw [hb8,hq0] at tail1
  change NoOverflow [9] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=4 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hc4,_hr1⟩
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,ha2,hb8,hc4]

private theorem two_eight_four_ng (s : List Nat)
    (h : NoOverflow [2,8,4] s 0 0) : s=[1,4,2] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨ha1,hp0⟩
  rw [ha1,hp0] at tail0
  change NoOverflow [8,4] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=4 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hb4,hq0⟩
  rw [hb4,hq0] at tail1
  change NoOverflow [4] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ := Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=2 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hc2,_hr0⟩
  have hnil : s3=[] := by cases tail2; rfl
  rw [hs0,hs1,hs2,hnil,ha1,hb4,hc2]

private theorem nine_thirteen_zero_g_false (s : List Nat)
    (h : OverflowTail [13,0] s 18 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,_ha,hp,_hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨_b,q,_s2,_hs1,_hb,hq,hy1,hv1,_tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  have hzero : lowDigit a q=0 := by omega
  have hsum : a+q=10*p := by
    simp only [SevenColumn.carry] at hy1
    simp only [SevenColumn.lowDigit] at hzero
    omega
  rcases (show p=0 ∨ p=1 by omega) with hp0 | hp1
  · have ha0 : a=0 := by omega
    simp only [hp0,ha0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hv0
    omega
  · have hacases : a=9 ∨ a=10 := by omega
    rcases hacases with ha9 | ha10
    · simp only [hp1,ha9,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hv0
      omega
    · simp only [hp1,ha10,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hv0
      omega

private theorem four_sixteen_nine_g_false (s : List Nat)
    (h : OverflowTail [16,9] s 13 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,_ha,hp,_hy0,hv0,_tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hlow : lowDigit a 1≤9 := by
    unfold SevenColumn.lowDigit
    omega
  have hdelay : lowDigit 13 p≤4 := by
    unfold SevenColumn.lowDigit
    omega
  omega

private theorem two_eight_four_g_false (s : List Nat)
    (h : OverflowTail [8,4] s 11 1 1) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,_hb,hq,hy1,hv1,_tail1⟩ := Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨ha6,hcarry⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      2 6 1 a p q (by decide) (by decide) (by decide)
      ha hp hq hy0 hv0 hy1
  rw [hcarry,ha6] at hv1
  rw [ha6] at hy1
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      6 p 4 b q hp hq hy1 hv1
  omega

private theorem actual_nongrowing_three_step
    (t L v0 v1 v2 : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[v0,v1,v2])
    (hng : ∀ s, NoOverflow [v0,v1,v2] s 0 0 → s=p)
    (hg : ∀ s, OverflowTail [v1,v2] s (overflowFirst v0)
      (SevenColumn.carry (overflowFirst v0) 0) 1 → False) :
    ∃ e, Canonical (orbit 196 (t-1)) e L ∧ t-1<t ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ i, i<L → nextColumns (columnSum e L) L i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      wordPrefix (columnSum e L) 3=p := by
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
  have hK : 4≤K := by omega
  have hip : wordPrefix (nextColumns q K) 3=[v0,v1,v2] := by
    calc
      wordPrefix (nextColumns q K) 3=wordPrefix (columnSum d L) 3 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
      _ = [v0,v1,v2] := hp
  have hmode : DecimalDigits.carry q K=0 := by
    by_cases hzero : DecimalDigits.carry q K=0
    · exact hzero
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have hone : DecimalDigits.carry q K=1 := by omega
      have hframe := growing_prefix_frame v0 [v1,v2] q K ha
        (by change 3≤K; omega) hone hip
      exact False.elim (hg _ hframe.2)
  have hrelation := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 3 [v0,v1,v2] ha (by omega) hmode hip
  have hsource := hng _ hrelation
  have hKL : K=L := by simpa [nextWidth,hmode] using hwidth
  subst K
  exact ⟨e,he,by omega,hwidth,hcols,hmode,hsource⟩

theorem one_four_two_zero_reverse_growing_impossible
    (p q : Nat → Nat) (K L : Nat)
    (hK : 4≤K) (ha : Admissible K p) (hq : Admissible L q)
    (hwidth : K+1=L)
    (hcols : ∀ i, i<L → nextColumns p K i=q i)
    (hg : DecimalDigits.carry p K=1)
    (hp : wordPrefix q 3=[1,4,2])
    (hback : DecimalDigits.carry q (L-3)=0) : False := by
  have hip : wordPrefix (nextColumns p K) 3=[1,4,2] := by
    calc
      wordPrefix (nextColumns p K) 3=wordPrefix q 3 := by
        change [nextColumns p K 0,nextColumns p K 1,nextColumns p K 2]=
          [q 0,q 1,q 2]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
      _ = [1,4,2] := hp
  have hframe := growing_prefix_frame 1 [4,2] p K ha
    (by change 3≤K; omega) hg hip
  have hp0 : p 0=10 := hframe.1
  have hq1 : q 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hq2 : q 2=2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hl1 : DecimalDigits.carry p 1=1 := by
    change SevenColumn.carry (p 0) 0=1
    rw [hp0]
    rfl
  let a := DecimalDigits.carry p (K-1)
  let b := DecimalDigits.carry p (K-2)
  let c := DecimalDigits.carry p (K-3)
  have hbits (i : Nat) (hi : i≤K) : DecimalDigits.carry p i<2 := by
    have h := DecimalDigits.carry_bounded p K ha.2.2.1 i hi
    omega
  have hab : a<2 := hbits (K-1) (Nat.sub_le K 1)
  have hbb : b<2 := hbits (K-2) (Nat.sub_le K 2)
  have hcb : c<2 := hbits (K-3) (Nat.sub_le K 3)
  have hr0 := (nineThirteenAccepted% reverse_frame) p K 0 ha (by omega)
  change SevenColumn.carry (p 0) a=DecimalDigits.carry p K at hr0
  rw [hp0,hg] at hr0
  have hr1 := (nineThirteenAccepted% reverse_frame) p K 1 ha (by omega)
  change SevenColumn.carry (p 1) b=a at hr1
  have hem1 := (nineThirteenAccepted% growing_emission)
    p K 1 ha (by omega) (by decide) hg
  change nextColumns p K 1=lowDigit (p 1) (DecimalDigits.carry p 1)+
    lowDigit (p 0) a at hem1
  rw [hcols 1 (by omega),hq1,hl1,hp0] at hem1
  obtain ⟨hp1,hcarry2⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 3 1 (p 1) a b (by decide) (by decide) (by decide)
      (by have h := ha.2.2.1 1 (by omega); omega) hab hbb hr0 hem1 hr1
  have hl2 : DecimalDigits.carry p 2=a := by
    change SevenColumn.carry (p 1) (DecimalDigits.carry p 1)=a
    rw [hl1]
    exact hcarry2
  have hr2 := (nineThirteenAccepted% reverse_frame) p K 2 ha (by omega)
  change SevenColumn.carry (p 2) c=b at hr2
  have hem2 := (nineThirteenAccepted% growing_emission)
    p K 2 ha (by omega) (by decide) hg
  change nextColumns p K 2=lowDigit (p 2) (DecimalDigits.carry p 2)+
    lowDigit (p 1) b at hem2
  rw [hcols 2 (by omega),hq2,hl2,hp1] at hem2
  have ha1 : a=1 := by
    by_cases ha0 : a=0
    · have hdelay : lowDigit (3+9*a) b=3+b := by
        rw [ha0]
        unfold SevenColumn.lowDigit
        omega
      rw [hdelay] at hem2
      omega
    · omega
  have hdelay : lowDigit (3+9*a) b=2+b := by
    rw [ha1]
    unfold SevenColumn.lowDigit
    omega
  rw [hdelay,ha1] at hem2
  have hb0 : b=0 := by omega
  have hlow : lowDigit (p 2) 1=0 := by omega
  have hp2 : p 2=9 := by
    have hbound := ha.2.2.1 2 (by omega)
    simp only [SevenColumn.lowDigit] at hlow
    omega
  have hc0 : c=0 := by
    rw [hp2,hb0] at hr2
    simp only [SevenColumn.carry] at hr2
    omega
  have hl3 : DecimalDigits.carry p 3=1 := by
    change SevenColumn.carry (p 2) (DecimalDigits.carry p 2)=1
    rw [hp2,hl2,ha1]
    rfl
  exact GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
    p q K L 3 ha hq hwidth hcols hg (by decide) (by omega)
    hp2 hl3 hc0 hback

theorem actual_nine_thirteen_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[9,13,0]) : False := by
  obtain ⟨x,hx,_htx,_hxwidth,_hxd,_hxmode,hxp⟩ :=
    actual_nongrowing_three_step t L 9 13 0 d [4,16,9] hL hd hp
      nine_thirteen_zero_ng nine_thirteen_zero_g_false
  obtain ⟨y,hy,_hty,_hywidth,_hyx,_hymode,hyp⟩ :=
    actual_nongrowing_three_step (t-1) L 4 16 9 x [2,8,4] hL hx hxp
      four_sixteen_nine_ng four_sixteen_nine_g_false
  obtain ⟨z,hz,_htz,_hzwidth,hzy,hzmode,hzp⟩ :=
    actual_nongrowing_three_step (t-1-1) L 2 8 4 y [1,4,2] hL hy hyp
      two_eight_four_ng two_eight_four_g_false
  have hza := canonical_admissible _ _ _ hz
  have hz0 : columnSum z L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hzp
  have hz1 : columnSum z L 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hzp
  have hz2 : columnSum z L 2=2 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hzp
  have hy2 : columnSum y L 2=4 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hyp
  have hzlow2 : DecimalDigits.carry (columnSum z L) 2=0 := by
    simp only [DecimalDigits.carry,hz0,hz1,Nat.reduceAdd,Nat.reduceDiv]
  have hzbit := DecimalDigits.carry_bounded (columnSum z L) L
    hza.2.2.1 (L-3) (Nat.sub_le L 3)
  have hem := (nineThirteenAccepted% nongrowing_emission)
    (columnSum z L) L 2 hza (by omega) hzmode
  simp only [Nat.reduceAdd] at hem
  rw [hzy 2 (by omega),hy2,hz2,hzlow2] at hem
  have hzback : DecimalDigits.carry (columnSum z L) (L-3)=0 := by
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] at hem
    omega
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive (t-1-1-1) L z (by omega) hz
  obtain ⟨w,K,hw,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      (t-1-1-1) L z ht (by omega) hz hz0
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  exact one_four_two_zero_reverse_growing_impossible
    (columnSum w K) (columnSum z L) K L (by omega)
    (canonical_admissible _ _ _ hw) hza hKL hcols hg hzp hzback

#print axioms one_four_two_zero_reverse_growing_impossible
#print axioms actual_nine_thirteen_zero_impossible

end Actual196NineThirteenZeroObstruction
