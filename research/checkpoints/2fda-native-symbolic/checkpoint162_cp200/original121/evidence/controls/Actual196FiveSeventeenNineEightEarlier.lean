import Lean
import P196.Actual196ElevenSixOneHighSixthBits
import P196.Actual196C2BOneJZeroFirstGrowingNinePort

/-!
The surviving actual [5,17,14,11,9,8] row has two SAME nongrowing predecessors.
The first is [2,18,16,15,9,3]; the second retains both
[1,9,8,7,9,11] and [1,9,8,7,14,11], with their distinct reverse-sixth ports.

The three short actual-predecessor/mode utilities are exact attributed copies
from the preceding D-bit source and receive no new proof credit. Accepted
folded-column utilities are referenced through their existing private names.
No global actual-history exclusion is asserted.
-/
namespace Actual196FiveSeventeenNineEightEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196ElevenSixOneHighSixthBits

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fiveSeventeenEarlierAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingNinePort
    (`Actual196C2BOneJZeroFirstGrowingNinePort ++ n.getId)))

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

private theorem two_eighteen_sixteen_fifteen_four_four_ng (s : List Nat)
    (h : NoOverflow [2,18,16,15,4,4] s 0 0) :
    s=[1,9,8,7,12,1] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [18,16,15,4,4] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=9 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [16,15,4,4] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=8 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [15,4,4] s3 0 0 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=7 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [4,4] s4 0 1 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : e=12 ∧ n=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen with ⟨hev,hnv⟩
  rw [hev,hnv] at tail4
  change NoOverflow [4] s5 1 0 at tail4
  obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
  have hfm : f=1 ∧ m=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
    omega
  rcases hfm with ⟨hfv,hmv⟩
  rw [hfv,hmv] at tail5
  change NoOverflow [] s6 0 1 at tail5
  have hs6 : s6=[] := by cases tail5; rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,hav,hbv,hcv,hdv,hev,hfv]

private theorem five_seventeen_nine_eight_ng (s : List Nat)
    (h : NoOverflow [5,17,14,11,9,8] s 0 0) :
    s=[2,18,16,15,4,4] ∨ s=[2,18,16,15,9,3] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=2 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [17,14,11,9,8] s1 0 1 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=18 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [14,11,9,8] s2 1 1 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=16 ∧ r=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [11,9,8] s3 1 1 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=15 ∧ z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [9,8] s4 1 0 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : n=0 ∧ (e=4 ∨ e=9) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen.2 with he4 | he9
  · rw [he4,hen.1] at tail4
    change NoOverflow [8] s5 0 0 at tail4
    obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
    have hfm : f=4 ∧ m=0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
      omega
    have hnil : s6=[] := by cases tail5; rfl
    left
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,he4,hfm.1]
  · rw [he9,hen.1] at tail4
    change NoOverflow [8] s5 1 0 at tail4
    obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
    have hfm : f=3 ∧ m=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
      omega
    have hnil : s6=[] := by cases tail5; rfl
    right
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,he9,hfm.1]

private theorem two_eighteen_sixteen_fifteen_nine_three_ng (s : List Nat)
    (h : NoOverflow [2,18,16,15,9,3] s 0 0) :
    ∃ w, w<2 ∧ s=[1,9,8,7,9+5*w,11] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy0 hv0
    omega
  rcases hap with ⟨hav,hpv⟩
  rw [hav,hpv] at tail0
  change NoOverflow [18,16,15,9,3] s1 0 0 at tail0
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b=9 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  rcases hbq with ⟨hbv,hqv⟩
  rw [hbv,hqv] at tail1
  change NoOverflow [16,15,9,3] s2 0 0 at tail1
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c=8 ∧ r=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  rcases hcr with ⟨hcv,hrv⟩
  rw [hcv,hrv] at tail2
  change NoOverflow [15,9,3] s3 0 0 at tail2
  obtain ⟨d,z,s4,hs3,hd,hz,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  have hdz : d=7 ∧ z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy3 hv3
    omega
  rcases hdz with ⟨hdv,hzv⟩
  rw [hdv,hzv] at tail3
  change NoOverflow [9,3] s4 0 1 at tail3
  obtain ⟨e,n,s5,hs4,he,hn,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have hen : n=1 ∧ (e=9 ∨ e=14) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy4 hv4
    omega
  rcases hen.2 with he9 | he14
  · rw [he9,hen.1] at tail4
    change NoOverflow [3] s5 0 1 at tail4
    obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
    have hfm : f=11 ∧ m=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
      omega
    have hnil : s6=[] := by cases tail5; rfl
    refine ⟨0,by decide,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,he9,hfm.1]
  · rw [he14,hen.1] at tail4
    change NoOverflow [3] s5 1 1 at tail4
    obtain ⟨f,m,s6,hs5,hf,hm,hy5,hv5,tail5⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail4
    have hfm : f=11 ∧ m=0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy5 hv5
      omega
    have hnil : s6=[] := by cases tail5; rfl
    refine ⟨1,by decide,?_⟩
    rw [hs0,hs1,hs2,hs3,hs4,hs5,hnil,hav,hbv,hcv,hdv,he14,hfm.1]

private theorem one_nine_eight_seven_width
    (K w : Nat) (q : Nat → Nat)
    (hK : 6≤K) (hw : w<2) (ha : Admissible K q)
    (hp : wordPrefix q 6=[1,9,8,7,9+5*w,11]) : 11≤K := by
  have hq0 : q 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hq1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hq2 : q 2=8 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hq3 : q 3=7 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hq4 : q 4=9+5*w := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hq5 : q 5=11 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have _hw_preserved := hw
  by_cases hlarge : 11≤K
  · exact hlarge
  · rcases (show K=6 ∨ K=7 ∨ K=8 ∨ K=9 ∨ K=10 by omega) with h6 | h7 | h8 | h9 | h10
    · have hs := ha.2.2.2.1 0 (by omega)
      simp only [h6,Nat.reduceSub,hq0,hq5] at hs <;> omega
    · have hs := ha.2.2.2.1 1 (by omega)
      simp only [h7,Nat.reduceSub,hq1,hq5] at hs <;> omega
    · have hs := ha.2.2.2.1 2 (by omega)
      simp only [h8,Nat.reduceSub,hq2,hq5] at hs <;> omega
    · have hs := ha.2.2.2.1 3 (by omega)
      simp only [h9,Nat.reduceSub,hq3,hq5] at hs <;> omega
    · have hs := ha.2.2.2.1 4 (by omega)
      simp only [h10,Nat.reduceSub,hq4,hq5] at hs <;> omega

private theorem one_nine_eight_seven_sixth_ports
    (K w : Nat) (q : Nat → Nat)
    (hK : 6≤K) (hw : w<2) (ha : Admissible K q)
    (hmode : DecimalDigits.carry q K=0)
    (hp : wordPrefix q 6=[1,9,8,7,9+5*w,11])
    (hout5 : nextColumns q K 5=3) :
    DecimalDigits.carry q 5=w ∧ DecimalDigits.carry q 6=1 ∧
      DecimalDigits.carry q (K-5)=1 ∧
      DecimalDigits.carry q (K-6)+w=1 := by
  have hq0 : q 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hq1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hq2 : q 2=8 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hq3 : q 3=7 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hq4 : q 4=9+5*w := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hq5 : q 5=11 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hl5 : DecimalDigits.carry q 5=w := by
    rcases (show w=0 ∨ w=1 by omega) with hw0 | hw1
    · simp only [DecimalDigits.carry,hq0,hq1,hq2,hq3,hq4,hw0,
        Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv]
    · simp only [DecimalDigits.carry,hq0,hq1,hq2,hq3,hq4,hw1,
        Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv]
  have hl6 : DecimalDigits.carry q 6=1 := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=1
    rw [hq5,hl5]
    rcases (show w=0 ∨ w=1 by omega) with hw0 | hw1
    · rw [hw0] <;> rfl
    · rw [hw1] <;> rfl
  let n := DecimalDigits.carry q (K-6)
  have hn : n<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (Nat.sub_le K 6)
    omega
  have hrev := (fiveSeventeenEarlierAccepted% reverse_frame) q K 5 ha (by omega)
  change SevenColumn.carry (q 5) n=DecimalDigits.carry q (K-5) at hrev
  rw [hq5] at hrev
  have hb5 : DecimalDigits.carry q (K-5)=1 := by
    rcases (show n=0 ∨ n=1 by omega) with hn0 | hn1
    · rw [hn0] at hrev
      exact hrev.symm
    · rw [hn1] at hrev
      exact hrev.symm
  have hem := (fiveSeventeenEarlierAccepted% nongrowing_emission)
    q K 5 ha (by omega) hmode
  simp only [Nat.reduceAdd,hout5,hq5,hl5] at hem
  change 3=lowDigit 11 w+lowDigit 11 n at hem
  have hmw : lowDigit 11 w=1+w := by
    unfold lowDigit
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show w<10 by omega)]
    change (1+w)%10=1+w
    exact Nat.mod_eq_of_lt (by omega)
  have hmn : lowDigit 11 n=1+n := by
    unfold lowDigit
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show n<10 by omega)]
    change (1+n)%10=1+n
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmw,hmn] at hem
  exact ⟨hl5,hl6,hb5,by change n+w=1; omega⟩

private theorem two_eighteen_nine_three_sixth_ports
    (K : Nat) (q : Nat → Nat)
    (hK : 6≤K) (ha : Admissible K q)
    (hmode : DecimalDigits.carry q K=0)
    (hp : wordPrefix q 6=[2,18,16,15,9,3])
    (hout5 : nextColumns q K 5=8) :
    DecimalDigits.carry q 6=0 ∧
      DecimalDigits.carry q (K-5)=0 ∧ DecimalDigits.carry q (K-6)=1 := by
  have hq0 : q 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hq1 : q 1=18 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hq2 : q 2=16 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hq3 : q 3=15 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hq4 : q 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hq5 : q 5=3 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hl5 : DecimalDigits.carry q 5=1 := by
    simp only [DecimalDigits.carry,hq0,hq1,hq2,hq3,hq4,
      Nat.reduceAdd,Nat.reduceDiv]
  have hl6 : DecimalDigits.carry q 6=0 := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=0
    simpa only [hq5,hl5] using (show SevenColumn.carry 3 1=0 from rfl)
  let n := DecimalDigits.carry q (K-6)
  have hn : n<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-6) (Nat.sub_le K 6)
    omega
  have hrev := (fiveSeventeenEarlierAccepted% reverse_frame) q K 5 ha (by omega)
  change SevenColumn.carry (q 5) n=DecimalDigits.carry q (K-5) at hrev
  rw [hq5] at hrev
  have hb5 : DecimalDigits.carry q (K-5)=0 := by
    rcases (show n=0 ∨ n=1 by omega) with hn0 | hn1
    · rw [hn0] at hrev
      exact hrev.symm
    · rw [hn1] at hrev
      exact hrev.symm
  have hem := (fiveSeventeenEarlierAccepted% nongrowing_emission)
    q K 5 ha (by omega) hmode
  simp only [Nat.reduceAdd,hout5,hq5,hl5] at hem
  change 8=4+(3+n)%10 at hem
  rw [Nat.mod_eq_of_lt (show 3+n<10 by omega)] at hem
  exact ⟨hl6,hb5,by change n=1; omega⟩

theorem actual_two_eighteen_sixteen_fifteen_four_four_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,18,16,15,4,4]) : False := by
  obtain ⟨e,K,he,hK,_hage,hwidth,_hcols,hip⟩ :=
    actual_previous_6_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 6=[2,18,16,15,4,4] := hip.trans hp
  by_cases hzero : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
      rw [if_pos hzero] at hwidth
      exact hwidth
    have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 6 [2,18,16,15,4,4] ha hK hzero hip'
    have heprefix := two_eighteen_sixteen_fifteen_four_four_ng _ rel
    have hbound := Actual196ElevenSixOneHighSixthBits.actual_one_nine_eight_seven_tail_bounds
      (t-1) K 5 1 e (by omega) (by decide) (by decide) he heprefix
    omega
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 2 [18,16,15,4,4] q K ha
      (by change 6≤K; exact hK) hg hip'
    exact two_eighteen_g_false [16,15,4,4] _ frame.2

def TwoEighteenNineThreeEarlierHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  11≤L ∧ ∃ e K w,
    Canonical (orbit 196 (t-1)) e K ∧ 11≤K ∧ K=L ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧ w<2 ∧
    wordPrefix (columnSum e K) 6=[1,9,8,7,9+5*w,11] ∧
    DecimalDigits.carry (columnSum e K) 5=w ∧
    DecimalDigits.carry (columnSum e K) 6=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-6)+w=1

theorem actual_two_eighteen_sixteen_fifteen_nine_three_earlier
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,18,16,15,9,3]) :
    TwoEighteenNineThreeEarlierHistory t L d := by
  obtain ⟨e,K,he,hK,hage,hwidth,hcols,hip⟩ :=
    actual_previous_6_prefix t L d hL hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip' : wordPrefix (nextColumns q K) 6=[2,18,16,15,9,3] := hip.trans hp
  have hmode : DecimalDigits.carry q K=0 := by
    by_cases hzero : DecimalDigits.carry q K=0
    · exact hzero
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have hg : DecimalDigits.carry q K=1 := by omega
      have frame := growing_prefix_frame 2 [18,16,15,9,3] q K ha
        (by change 6≤K; exact hK) hg hip'
      exact False.elim (two_eighteen_g_false [16,15,9,3] _ frame.2)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
    rw [if_pos hmode] at hwidth
    exact hwidth
  have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 6 [2,18,16,15,9,3] ha hK hmode hip'
  obtain ⟨w,hw,hprefix⟩ := two_eighteen_sixteen_fifteen_nine_three_ng _ rel
  have hK11 := one_nine_eight_seven_width K w q hK hw ha hprefix
  have hout5 : nextColumns q K 5=3 :=
    (hcols 5 (by omega)).trans
      (congrArg (fun xs : List Nat => xs.getD 5 0) hp)
  obtain ⟨hl5,hl6,hb5,hb6⟩ := one_nine_eight_seven_sixth_ports
    K w q hK hw ha hmode hprefix hout5
  exact ⟨by omega,e,K,w,he,hK11,hKL,hage,hwidth,hcols,hmode,hw,
    hprefix,hl5,hl6,hb5,hb6⟩

def FiveSeventeenNineEightEarlierHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  11≤L ∧ ∃ f K h M w,
    Canonical (orbit 196 (t-1)) f K ∧ 11≤K ∧ K=L ∧ t-1<t ∧
    nextWidth (columnSum f K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum f K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum f K) K=0 ∧
    wordPrefix (columnSum f K) 6=[2,18,16,15,9,3] ∧
    DecimalDigits.carry (columnSum f K) 6=0 ∧
    DecimalDigits.carry (columnSum f K) (K-5)=0 ∧
    DecimalDigits.carry (columnSum f K) (K-6)=1 ∧
    Canonical (orbit 196 (t-2)) h M ∧ 11≤M ∧ M=K ∧ t-2<t-1 ∧
    nextWidth (columnSum h M) M=K ∧
    (∀ i, i<K → nextColumns (columnSum h M) M i=columnSum f K i) ∧
    DecimalDigits.carry (columnSum h M) M=0 ∧ w<2 ∧
    wordPrefix (columnSum h M) 6=[1,9,8,7,9+5*w,11] ∧
    DecimalDigits.carry (columnSum h M) 5=w ∧
    DecimalDigits.carry (columnSum h M) 6=1 ∧
    DecimalDigits.carry (columnSum h M) (M-5)=1 ∧
    DecimalDigits.carry (columnSum h M) (M-6)+w=1

theorem actual_five_seventeen_nine_eight_earlier
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,17,14,11,9,8]) :
    FiveSeventeenNineEightEarlierHistory t L d := by
  obtain ⟨f,K,hf,hK,hage,hwidth,hcols,hip⟩ :=
    actual_previous_6_prefix t L d hL hd
  let q := columnSum f K
  have ha : Admissible K q := canonical_admissible _ _ _ hf
  have hip' : wordPrefix (nextColumns q K) 6=[5,17,14,11,9,8] := hip.trans hp
  have hmode : DecimalDigits.carry q K=0 := by
    by_cases hzero : DecimalDigits.carry q K=0
    · exact hzero
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have hg : DecimalDigits.carry q K=1 := by omega
      have frame := growing_prefix_frame 5 [17,14,11,9,8] q K ha
        (by change 6≤K; exact hK) hg hip'
      exact False.elim (five_seventeen_g_false [14,11,9,8] _ frame.2)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hwidth
    rw [if_pos hmode] at hwidth
    exact hwidth
  have rel := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q K 6 [5,17,14,11,9,8] ha hK hmode hip'
  have hprefix : wordPrefix q 6=[2,18,16,15,9,3] := by
    rcases five_seventeen_nine_eight_ng _ rel with hp4 | hp9
    · exact False.elim
        (actual_two_eighteen_sixteen_fifteen_four_four_impossible
          (t-1) K f (by omega) hf hp4)
    · exact hp9
  have hout5 : nextColumns q K 5=8 :=
    (hcols 5 (by omega)).trans
      (congrArg (fun xs : List Nat => xs.getD 5 0) hp)
  obtain ⟨fl6,fb5,fb6⟩ := two_eighteen_nine_three_sixth_ports
    K q hK ha hmode hprefix hout5
  obtain ⟨hK11,h,M,w,hh,hM,hMK,hageH,hwidthH,hcolsH,hmodeH,hw,
    hprefixH,hl5,hl6,hb5,hb6⟩ :=
    actual_two_eighteen_sixteen_fifteen_nine_three_earlier
      (t-1) K f (by omega) hf hprefix
  have htime : t-1-1=t-2 := by omega
  rw [htime] at hh hageH
  exact ⟨by omega,f,K,h,M,w,hf,hK11,hKL,hage,hwidth,hcols,hmode,hprefix,
    fl6,fb5,fb6,hh,hM,hMK,hageH,hwidthH,hcolsH,hmodeH,hw,hprefixH,
    hl5,hl6,hb5,hb6⟩

def ElevenFifteenTenEarlierHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 7≤K ∧ K=L ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    NoOverflow [11,15,10,3,9,18] (wordPrefix (columnSum e K) 6) 0 0 ∧
    wordPrefix (columnSum e K) 6=[5,17,14,11,9,8] ∧
    FiveSeventeenNineEightEarlierHistory (t-1) K e

theorem refine_eleven_fifteen_ten_earlier
    (t L : Nat) (d : Nat → Nat)
    (old : ElevenFifteenTenNongrowingHistory t L d) :
    ElevenFifteenTenEarlierHistory t L d := by
  obtain ⟨e,K,he,hK,hKL,hage,hwidth,hcols,hmode,hrel,hprefix⟩ := old
  exact ⟨e,K,he,hK,hKL,hage,hwidth,hcols,hmode,hrel,hprefix,
    actual_five_seventeen_nine_eight_earlier (t-1) K e hK he hprefix⟩

theorem eleven_fifteen_ten_earlier_preserves
    (t L : Nat) (d : Nat → Nat)
    (h : ElevenFifteenTenEarlierHistory t L d) :
    ElevenFifteenTenNongrowingHistory t L d := by
  obtain ⟨e,K,he,hK,hKL,hage,hwidth,hcols,hmode,hrel,hprefix,_earlier⟩ := h
  exact ⟨e,K,he,hK,hKL,hage,hwidth,hcols,hmode,hrel,hprefix⟩

theorem actual_eleven_six_one_high_sixth_earlier
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,6+9*a,1+9*b,3,9,18]) :
    a=1 ∧ b=1 ∧ ElevenFifteenTenEarlierHistory t L d := by
  obtain ⟨ha1,hb1,old⟩ :=
    Actual196ElevenSixOneHighSixthBits.actual_eleven_six_one_high_sixth_bits
      t L a b d hL ha hb hd hp
  exact ⟨ha1,hb1,refine_eleven_fifteen_ten_earlier t L d old⟩

#print axioms actual_two_eighteen_sixteen_fifteen_four_four_impossible
#print axioms actual_two_eighteen_sixteen_fifteen_nine_three_earlier
#print axioms actual_five_seventeen_nine_eight_earlier
#print axioms refine_eleven_fifteen_ten_earlier
#print axioms eleven_fifteen_ten_earlier_preserves
#print axioms actual_eleven_six_one_high_sixth_earlier

end Actual196FiveSeventeenNineEightEarlier

