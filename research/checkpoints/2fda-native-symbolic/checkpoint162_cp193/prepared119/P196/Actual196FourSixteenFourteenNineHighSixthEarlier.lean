import Lean
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196C2BOneJZeroFirstGrowingNinePort

/-!
The remaining high-sixth, fourth-nine nongrowing branch has SAME actual
predecessors [2,8,7,4,13,8] and [11,6+9*a,1+9*b,3,9,18].
Every canonical time, width, complete map, mode and sixth reverse port is
retained. The two source bits and final reverse bit remain independent.

The local [1,4,3,12] argument uses the attributed fourth-output bound from
the earlier fourth-four packet; it does not reproduce an accepted proof.
The accepted private folded-column utilities are referenced, not copied.
-/
namespace Actual196FourSixteenFourteenNineHighSixthEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fourSixteenNineEarlierAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingNinePort
    (`Actual196C2BOneJZeroFirstGrowingNinePort ++ n.getId)))

private theorem one_four_three_twelve_g_false (s : List Nat)
    (h : OverflowTail [4,3,12] s 10 1 1) : False := by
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
  have hv2' : 12=lowDigit c q+lowDigit (0+9*q) r := by
    simpa only [Nat.zero_add] using hv2
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      0 q 12 c r hq hr hy2' hv2'
  omega

private theorem actual_one_four_three_twelve_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,4,3,12]) : False := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  have hip : wordPrefix (nextColumns (columnSum e K) K) 4=[1,4,3,12] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 4=wordPrefix (columnSum d L) 4 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),hcols 3 (by omega)]
      _ = [1,4,3,12] := hp
  have frame := growing_prefix_frame 1 [4,3,12] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 4≤K; omega) hg hip
  exact one_four_three_twelve_g_false _ frame.2

private theorem two_eight_seven_four_ng (s : List Nat)
    (h : NoOverflow [2,8,7,4] s 0 0) : s=[1,4,3,12] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [8,7,4] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=4 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [7,4] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=3 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [4] s3 0 1 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=12 ∧ z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [] s4 1 0 at tail3
  have hnil : s4=[] := by cases tail3; rfl
  rw [hs0,hs1,hs2,hs3,hnil,hav,hbv,hcv,hdv]

private theorem three_to_thirteen_source_nine
    (a c d n : Nat) (ha : a<19) (hc : c<2) (hd : d<2) (hn : n<2)
    (hv : 13=lowDigit a c+lowDigit (3+9*c) d)
    (hr : SevenColumn.carry a n=d) :
    c=0 ∧ d=1 ∧ a=9 ∧ n=1 := by
  have hrem : lowDigit a c≤9 := by
    unfold SevenColumn.lowDigit
    omega
  have hc0 : c=0 := by
    by_cases hzero : c=0
    · exact hzero
    · have hc1 : c=1 := by omega
      have hdelay : lowDigit (3+9*c) d≤3 := by
        rw [hc1]
        unfold SevenColumn.lowDigit
        omega
      omega
  have hdelay : lowDigit (3+9*c) d=3+d := by
    rw [hc0]
    unfold SevenColumn.lowDigit
    omega
  rw [hc0] at hrem
  rw [hdelay,hc0] at hv
  have hd1 : d=1 := by omega
  have hlow : lowDigit a 0=9 := by omega
  have ha9 : a=9 := by
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hlow
    omega
  have hn1 : n=1 := by
    rw [ha9,hd1] at hr
    simp only [SevenColumn.carry] at hr
    omega
  exact ⟨hc0,hd1,ha9,hn1⟩

structure TwoEightSevenFourThirteenEightGrowingFrame
    (K : Nat) (q : Nat → Nat) : Prop where
  ports : ∃ a b m,
    a<2 ∧ b<2 ∧ m<2 ∧
    wordPrefix q 6=[11,6+9*a,1+9*b,3,9,18] ∧
    DecimalDigits.carry q 1=1 ∧
    DecimalDigits.carry q 2=a ∧
    DecimalDigits.carry q 3=b ∧
    DecimalDigits.carry q 4=0 ∧
    DecimalDigits.carry q 5=0 ∧
    DecimalDigits.carry q 6=1 ∧
    DecimalDigits.carry q (K-1)=a ∧
    DecimalDigits.carry q (K-2)=b ∧
    DecimalDigits.carry q (K-3)=0 ∧
    DecimalDigits.carry q (K-4)=1 ∧
    DecimalDigits.carry q (K-5)=1 ∧
    DecimalDigits.carry q (K-6)=m ∧
    SevenColumn.carry (q 5) m=1

theorem two_eight_seven_four_thirteen_eight_growing_frame
    (K : Nat) (q : Nat → Nat)
    (hK : 6≤K) (ha : Admissible K q)
    (hg : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 6=[2,8,7,4,13,8]) :
    TwoEightSevenFourThirteenEightGrowingFrame K q := by
  have frame := growing_prefix_frame 2 [8,7,4,13,8] q K ha
    (by change 6≤K; exact hK) hg hp
  have hq0 : q 0=11 := frame.1
  have hy1 : nextColumns q K 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hy2 : nextColumns q K 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hy3 : nextColumns q K 3=4 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hy4 : nextColumns q K 4=13 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hy5 : nextColumns q K 5=8 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hl1 : DecimalDigits.carry q 1=1 := by
    change SevenColumn.carry (q 0) 0=1
    rw [hq0]
    rfl
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let d := DecimalDigits.carry q (K-4)
  let n := DecimalDigits.carry q (K-5)
  let m := DecimalDigits.carry q (K-6)
  have hbit (i : Nat) (hi : i≤K) : DecimalDigits.carry q i<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 i hi
    omega
  have hab : a<2 := hbit (K-1) (Nat.sub_le K 1)
  have hbb : b<2 := hbit (K-2) (Nat.sub_le K 2)
  have hcb : c<2 := hbit (K-3) (Nat.sub_le K 3)
  have hdb : d<2 := hbit (K-4) (Nat.sub_le K 4)
  have hnb : n<2 := hbit (K-5) (Nat.sub_le K 5)
  have hmb : m<2 := hbit (K-6) (Nat.sub_le K 6)
  have hr0 := (fourSixteenNineEarlierAccepted% reverse_frame) q K 0 ha (by omega)
  simp only [Nat.zero_add,Nat.sub_zero,hq0,hg] at hr0
  change SevenColumn.carry 11 a=1 at hr0
  have hr1 := (fourSixteenNineEarlierAccepted% reverse_frame) q K 1 ha (by omega)
  change SevenColumn.carry (q 1) b=a at hr1
  have hem1 := (fourSixteenNineEarlierAccepted% growing_emission) q K 1 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy1,hl1,hq0] at hem1
  obtain ⟨hq1,hcarry2⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      2 6 1 (q 1) a b (by decide) (by decide) (by decide)
      (by have h := ha.2.2.1 1 (by omega); omega)
      hab hbb hr0 hem1 hr1
  have hl2 : DecimalDigits.carry q 2=a := by
    change SevenColumn.carry (q 1) (DecimalDigits.carry q 1)=a
    rw [hl1]
    exact hcarry2
  have hr2 := (fourSixteenNineEarlierAccepted% reverse_frame) q K 2 ha (by omega)
  change SevenColumn.carry (q 2) c=b at hr2
  have hem2 := (fourSixteenNineEarlierAccepted% growing_emission) q K 2 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy2,hl2,hq1] at hem2
  have hr1' : SevenColumn.carry (6+9*a) b=a := by
    simpa only [hq1] using hr1
  obtain ⟨hq2,hcarry3⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      6 1 a (q 2) b c (by decide) (by decide) hab
      (by have h := ha.2.2.1 2 (by omega); omega)
      hbb hcb hr1' hem2 hr2
  have hl3 : DecimalDigits.carry q 3=b := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2)=b
    rw [hl2]
    exact hcarry3
  have hr3 := (fourSixteenNineEarlierAccepted% reverse_frame) q K 3 ha (by omega)
  change SevenColumn.carry (q 3) d=c at hr3
  have hem3 := (fourSixteenNineEarlierAccepted% growing_emission) q K 3 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy3,hl3,hq2] at hem3
  have hr2' : SevenColumn.carry (1+9*b) c=b := by
    simpa only [hq2] using hr2
  obtain ⟨hq3,hcarry4⟩ :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      1 3 b (q 3) c d (by decide) (by decide) hbb
      (by have h := ha.2.2.1 3 (by omega); omega)
      hcb hdb hr2' hem3 hr3
  have hl4' : DecimalDigits.carry q 4=c := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=c
    rw [hl3]
    exact hcarry4
  have hr4 := (fourSixteenNineEarlierAccepted% reverse_frame) q K 4 ha (by omega)
  change SevenColumn.carry (q 4) n=d at hr4
  have hem4 := (fourSixteenNineEarlierAccepted% growing_emission) q K 4 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy4,hl4',hq3] at hem4
  obtain ⟨hc0,hd1,hq4,hn1⟩ := three_to_thirteen_source_nine
    (q 4) c d n (by have h := ha.2.2.1 4 (by omega); omega)
      hcb hdb hnb hem4 hr4
  have hq3' : q 3=3 := by simpa only [hc0,Nat.mul_zero,Nat.add_zero] using hq3
  have hl4 : DecimalDigits.carry q 4=0 := hl4'.trans hc0
  have hl5 : DecimalDigits.carry q 5=0 := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=0
    rw [hq4,hl4]
    rfl
  have hr5 := (fourSixteenNineEarlierAccepted% reverse_frame) q K 5 ha (by omega)
  change SevenColumn.carry (q 5) m=n at hr5
  rw [hn1] at hr5
  have hem5 := (fourSixteenNineEarlierAccepted% growing_emission) q K 5 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub,hy5,hl5,hq4,hn1,
    SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hem5
  have hq5 : q 5=18 := by
    have hbound := ha.2.2.1 5 (by omega)
    simp only [SevenColumn.carry] at hr5
    omega
  have hl6 : DecimalDigits.carry q 6=1 := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=1
    rw [hq5,hl5]
    rfl
  have hprefix : wordPrefix q 6=[11,6+9*a,1+9*b,3,9,18] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    rw [hq0,hq1,hq2,hq3',hq4,hq5]
  refine ⟨?_⟩
  exact ⟨a,b,m,hab,hbb,hmb,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    rfl,rfl,hc0,hd1,hn1,rfl,hr5⟩

theorem actual_two_eight_seven_four_thirteen_eight_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,8,7,4,13,8]) :
    ∃ e K,
      Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      TwoEightSevenFourThirteenEightGrowingFrame K (columnSum e K) := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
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
  have hip : wordPrefix (nextColumns q K) 6=[2,8,7,4,13,8] := by
    calc
      wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,
            columnSum d L 3,columnSum d L 4,columnSum d L 5]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
      _ = [2,8,7,4,13,8] := hp
  have hg : DecimalDigits.carry q K=1 := by
    by_cases hzero : DecimalDigits.carry q K=0
    · have hKL : K=L := by simpa [nextWidth,hzero] using hwidth
      have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip
      change wordPrefix (nextColumns q K) 4=[2,8,7,4] at hip4
      have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
        q K 4 [2,8,7,4] ha (by omega) hzero hip4
      have hp' := two_eight_seven_four_ng _ rel
      exact False.elim (actual_one_four_three_twelve_impossible
        (t-1) K e (by omega) he hp')
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1=L := by simpa [nextWidth,hg] using hwidth
  exact ⟨e,K,he,hK,by omega,hKL,hwidth,hcols,hg,
    two_eight_seven_four_thirteen_eight_growing_frame K q hK ha hg hip⟩

private theorem four_sixteen_nine_high_sixth_ng (v : Nat) (s : List Nat) (hv : v<2)
    (h : NoOverflow [4,16,14,9,6,17+v] s 0 0) : s=[2,8,7,4,13,8] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=2 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [16,14,9,6,17+v] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=8 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [14,9,6,17+v] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=7 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [9,6,17+v] s3 0 0 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=4 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [6,17+v] s4 0 1 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : e=13 ∧ n=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen with ⟨hev,hnv⟩
  rw [hev,hnv] at tail4
  change NoOverflow [17+v] s5 1 0 at tail4
  obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have hfm : f=8 ∧ m=v := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
    omega
  rcases hfm with ⟨hfv,hmv⟩
  rw [hfv,hmv] at tail5
  change NoOverflow [] s6 0 v at tail5
  have hnil : s6=[] := by cases tail5; rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,hev,hfv]

private theorem four_sixteen_g_false (p s : List Nat)
    (h : OverflowTail (16::p) s 13 1 1) : False := by
  obtain ⟨a,z,_s1,_hs0,_ha,hz,hy,hv,_tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hbound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      4 1 16 a z (by decide) hz hy hv
  omega

private theorem four_sixteen_nine_high_width
    (L v : Nat) (q : Nat → Nat)
    (hL : 6≤L) (ha : Admissible L q)
    (hp : wordPrefix q 6=[4,16,14,9,6,17+v]) : 11≤L := by
  have hq0 : q 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hq1 : q 1=16 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hq2 : q 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hq3 : q 3=9 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hq4 : q 4=6 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hq5 : q 5=17+v := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  by_cases hlarge : 11≤L
  · exact hlarge
  · rcases (show L=6 ∨ L=7 ∨ L=8 ∨ L=9 ∨ L=10 by omega) with h6 | h7 | h8 | h9 | h10
    · have hs := ha.2.2.2.1 0 (by omega)
      simp only [h6,Nat.reduceSub,hq0,hq5] at hs
      omega
    · have hs := ha.2.2.2.1 1 (by omega)
      simp only [h7,Nat.reduceSub,hq1,hq5] at hs
      omega
    · have hs := ha.2.2.2.1 2 (by omega)
      simp only [h8,Nat.reduceSub,hq2,hq5] at hs
      omega
    · have hs := ha.2.2.2.1 3 (by omega)
      simp only [h9,Nat.reduceSub,hq3,hq5] at hs
      omega
    · have hs := ha.2.2.2.1 4 (by omega)
      simp only [h10,Nat.reduceSub,hq4,hq5] at hs
      omega

private theorem two_eight_seven_four_sixth_ports
    (K v : Nat) (q : Nat → Nat)
    (hK : 6≤K) (ha : Admissible K q)
    (hmode : DecimalDigits.carry q K=0)
    (hp : wordPrefix q 6=[2,8,7,4,13,8])
    (hout5 : nextColumns q K 5=17+v) :
    DecimalDigits.carry q 6=0 ∧
      DecimalDigits.carry q (K-5)=0 ∧
      DecimalDigits.carry q (K-6)=v := by
  have hq0 : q 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hq1 : q 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hq2 : q 2=7 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hq3 : q 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hq4 : q 4=13 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hq5 : q 5=8 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hl5 : DecimalDigits.carry q 5=1 := by
    simp only [DecimalDigits.carry,hq0,hq1,hq2,hq3,hq4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hl6 : DecimalDigits.carry q 6=0 := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=0
    rw [hq5,hl5]
    rfl
  let n := DecimalDigits.carry q (K-6)
  have hn : n<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (Nat.sub_le K 6)
    omega
  have hrev := (fourSixteenNineEarlierAccepted% reverse_frame)
    q K 5 ha (by omega)
  change SevenColumn.carry (q 5) n=DecimalDigits.carry q (K-5) at hrev
  rw [hq5] at hrev
  have hb5 : DecimalDigits.carry q (K-5)=0 := by
    simp only [SevenColumn.carry] at hrev
    omega
  have hem := (fourSixteenNineEarlierAccepted% nongrowing_emission)
    q K 5 ha (by omega) hmode
  simp only [Nat.reduceAdd,hout5,hq5,hl5] at hem
  change 17+v=lowDigit 8 1+lowDigit 8 n at hem
  have hnV : n=v := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega
  exact ⟨hl6,hb5,hnV⟩

def FourSixteenNineHighSixthEarlierHistory
    (t L v : Nat) (d : Nat → Nat) : Prop :=
  11≤L ∧ ∃ c K e H,
    Canonical (orbit 196 (t-1)) c K ∧ 11≤K ∧ K=L ∧ t-1<t ∧
    nextWidth (columnSum c K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum c K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum c K) K=0 ∧
    wordPrefix (columnSum c K) 6=[2,8,7,4,13,8] ∧
    DecimalDigits.carry (columnSum c K) 6=0 ∧
    DecimalDigits.carry (columnSum c K) (K-5)=0 ∧
    DecimalDigits.carry (columnSum c K) (K-6)=v ∧
    Canonical (orbit 196 (t-2)) e H ∧ 10≤H ∧ H+1=K ∧ t-2<t-1 ∧
    nextWidth (columnSum e H) H=K ∧
    (∀ i, i<K → nextColumns (columnSum e H) H i=columnSum c K i) ∧
    DecimalDigits.carry (columnSum e H) H=1 ∧
    TwoEightSevenFourThirteenEightGrowingFrame H (columnSum e H)

theorem actual_four_sixteen_fourteen_nine_high_sixth_earlier
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,16,14,9,6,17+v]) :
    FourSixteenNineHighSixthEarlierHistory t L v d := by
  have hL11 := four_sixteen_nine_high_width L v (columnSum d L)
    hL (canonical_admissible _ _ _ hd) hp
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨c,K,hc,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum c K
  have ha : Admissible K q := canonical_admissible _ _ _ hc
  change nextWidth q K=L at hwidth
  change ∀ i, i<L → nextColumns q K i=columnSum d L i at hcols
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK6 : 6≤K := by omega
  have hip : wordPrefix (nextColumns q K) 6=[4,16,14,9,6,17+v] := by
    calc
      wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,
            columnSum d L 3,columnSum d L 4,columnSum d L 5]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
      _ = [4,16,14,9,6,17+v] := hp
  have hmode : DecimalDigits.carry q K=0 := by
    by_cases hzero : DecimalDigits.carry q K=0
    · exact hzero
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have hg : DecimalDigits.carry q K=1 := by omega
      have frame := growing_prefix_frame 4 [16,14,9,6,17+v] q K ha
        (by change 6≤K; exact hK6) hg hip
      exact False.elim (four_sixteen_g_false [14,9,6,17+v] _ frame.2)
  have hKL : K=L := by simpa [nextWidth,hmode] using hwidth
  have hK11 : 11≤K := by omega
  have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 6 [4,16,14,9,6,17+v] ha hK6 hmode hip
  have hprefix := four_sixteen_nine_high_sixth_ng v _ hv rel
  have hout5 : nextColumns q K 5=17+v :=
    (hcols 5 (by omega)).trans
      (congrArg (fun xs : List Nat => xs.getD 5 0) hp)
  obtain ⟨hl6,hb5,hb6⟩ := two_eight_seven_four_sixth_ports
    K v q hK6 ha hmode hprefix hout5
  obtain ⟨e,H,he,_hH6,hage,hHK,hwidthEC,hcolsEC,hmodeE,hframe⟩ :=
    actual_two_eight_seven_four_thirteen_eight_growing_predecessor
      (t-1) K c (by omega) hc hprefix
  have htime : t-1-1=t-2 := by omega
  rw [htime] at he hage
  exact ⟨hL11,c,K,e,H,hc,hK11,hKL,by omega,hwidth,hcols,hmode,
    hprefix,hl6,hb5,hb6,he,by omega,hHK,hage,hwidthEC,hcolsEC,hmodeE,hframe⟩

#print axioms two_eight_seven_four_thirteen_eight_growing_frame
#print axioms actual_two_eight_seven_four_thirteen_eight_growing_predecessor
#print axioms actual_four_sixteen_fourteen_nine_high_sixth_earlier

end Actual196FourSixteenFourteenNineHighSixthEarlier
