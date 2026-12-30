import P196.Actual196C2BOneNongrowingEarlier
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
The same terminal growing source in the original b-one nongrowing
history has first port zero. The excluded first-port-one branch keeps
all genuine incoming modes until the three actual nongrowing links are
forced. Its final head-one row has fourth at most six, whereas its
growing balance requires at least seven.
The earlier complete histories and their other growing branch remain.
This source has not entered native verification.
-/
namespace Actual196C2BOneNongrowingFirstPort

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196C2BOneNongrowingEarlier
open Actual196C2BOneFifthCoupling Actual196C2BOneGrowingEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem ten_thirteen_forward_nongrowing
    (B C : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4≤K)
    (hp : wordPrefix (nextColumns q K) 4=[10,13,B,C]) :
    DecimalDigits.carry q K=0 := by
  by_cases hn : DecimalDigits.carry q K=0
  · exact hn
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hg : DecimalDigits.carry q K=1 := by omega
    have hhead := congrArg (fun s : List Nat => s.getD 0 0) hp
    have hsecond := congrArg (fun s : List Nat => s.getD 1 0) hp
    change nextColumns q K 0=10 at hhead
    change nextColumns q K 1=13 at hsecond
    have htail := actual_overflowTail q K 1 1 ha
      (by decide) (by omega) hg
    have hidx : K-1+1=K := by omega
    rw [Nat.sub_self,hidx,hg] at htail
    change OverflowTail [nextColumns q K 1] [q 1]
      (q 0) (DecimalDigits.carry q 1) 1 at htail
    have hemit := folded_emission_overflow q K 0 ha.1 hg
    have hout : nextColumns q K 0=1+lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hg,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter : 10=1+lowDigit (q 0) 0 := hhead.symm.trans hout
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    have hq0bound : q 0<19 := by have hb := ha.2.2.1 0 ha.1; omega
    obtain ⟨_hv,hfirst⟩ := overflowFirst_eq hq0bound hz hy houter
    have hq0 : q 0=9 := by simpa only [overflowFirst,if_neg (by decide)] using hfirst.symm
    have hl1 : DecimalDigits.carry q 1=0 := by
      change (q 0+0)/10=0
      rw [hq0]
    rw [hsecond,hq0,hl1] at htail
    obtain ⟨A,p,_rest,_hs,_hA,hpbit,hreverse,he,_hend⟩ := overflow_uncons htail
    have hpOne : p=1 := by
      simp only [SevenColumn.carry] at hreverse
      omega
    rw [hpOne] at he
    simp only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he
    omega

private theorem ten_thirteen_seven_nongrowing_source
    (b c r : Nat) (hb : b<2) (hc : c<2) (hr : r<2)
    (s : List Nat)
    (h : NoOverflow [10,13,7+9*b,3+c+9*r] s 0 0) :
    ∃ D, s=[5,6,13+5*b,D] ∧ D+10*b=11+4*r+c*r := by
  obtain ⟨A,B,C,D,p,q,z,m,hs,hA,hB,hC,hD,hp,hq,hz,hm,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 10 13 (7+9*b) (3+c+9*r) s h
  have hstep0 : A=5 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases hstep0 with ⟨rfl,rfl⟩
  have hstep1 : B=6 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hstep1 with ⟨rfl,rfl⟩
  have hstep2 : C=13+5*b ∧ z+b=1 := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 ⊢
    <;> omega
  obtain ⟨hCeq,hzb⟩ := hstep2
  have hstep3 : D+10*b=11+4*r+c*r := by
    rw [hCeq] at hv3
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 ⊢
    <;> omega
  refine ⟨D,?_,hstep3⟩
  simpa only [hCeq] using hs

private theorem five_six_high_growing_impossible
    (b D : Nat) (s : List Nat)
    (h : OverflowTail [6,13+5*b,D] s 14 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z,_s2,_hs1,_hB,hz,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 5 1 1 A p z
    (by decide) (by decide) (by decide) hA hp hz
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using hy0)
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using he0) hy1
  rw [hAlow,hAeq] at he1
  rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.lowDigit] at he1
  <;> omega

private theorem five_six_high_nongrowing_source
    (b c r D : Nat) (hb : b<2) (hc : c<2) (hr : r<2)
    (hD : D+10*b=11+4*r+c*r)
    (s : List Nat) (h : NoOverflow [5,6,13+5*b,D] s 0 0) :
    ∃ E, s=[2,13,6+2*b,E] ∧ E=5+2*r+c*r+5*b := by
  obtain ⟨A,B,C,E,p,q,z,m,hs,hA,hB,hC,hE,hp,hq,hz,hm,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 5 6 (13+5*b) D s h
  have hstep0 : A=2 ∧ p=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases hstep0 with ⟨rfl,rfl⟩
  have hstep1 : B=13 ∧ q=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hstep1 with ⟨rfl,rfl⟩
  have hstep2 : C=6+2*b ∧ z=b := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 ⊢
    <;> omega
  obtain ⟨hCeq,hzb⟩ := hstep2
  have hstep3 : E=5+2*r+c*r+5*b := by
    rw [hCeq] at hv3
    rw [hzb] at hy3
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 hD ⊢
    <;> omega
  refine ⟨E,?_,hstep3⟩
  simpa only [hCeq] using hs

private theorem two_thirteen_growing_impossible
    (b E : Nat) (s : List Nat)
    (h : OverflowTail [13,6+2*b,E] s 11 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,_hA,hp,_hy0,he0,_tail0⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at he0
  omega

private theorem two_thirteen_middle_nongrowing_source
    (b c r E : Nat) (hb : b<2) (hc : c<2) (hr : r<2)
    (hE : E=5+2*r+c*r+5*b)
    (s : List Nat) (h : NoOverflow [2,13,6+2*b,E] s 0 0) :
    ∃ V, s=[1,6,13+b,V] ∧ V≤6 := by
  obtain ⟨A,B,C,V,p,q,z,m,hs,hA,hB,hC,hV,hp,hq,hz,hm,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 13 (6+2*b) E s h
  have hstep0 : A=1 ∧ p=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases hstep0 with ⟨rfl,rfl⟩
  have hstep1 : B=6 ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hstep1 with ⟨rfl,rfl⟩
  have hstep2 : C=13+b ∧ z=0 := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 ⊢
    <;> omega
  obtain ⟨hCeq,hz0⟩ := hstep2
  have hstep3 : V≤6 := by
    rw [hCeq] at hv3
    rw [hz0] at hy3
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 hE ⊢
    <;> omega
  refine ⟨V,?_,hstep3⟩
  simpa only [hCeq] using hs

private theorem one_six_high_delay_lower
    (b A p z m : Nat) (hb : b<2) (hA : A<19)
    (hp : p<2) (hz : z<2) (hm : m<2)
    (hreverse : SevenColumn.carry A m=z)
    (he : 13+b=lowDigit A p+lowDigit (5+9*p) z) :
    7≤lowDigit A m := by
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  <;> rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
  <;> rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
  <;> rcases (show m=0 ∨ m=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse he ⊢
  <;> omega

private theorem one_six_high_low_fourth_growing_impossible
    (b V : Nat) (hb : b<2) (hV : V≤6) (s : List Nat)
    (h : OverflowTail [6,13+b,V] s 10 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z,_s2,_hs1,hB,hz,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,m,_s3,_hs2,_hC,hm,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 5 1 A p z
    (by decide) (by decide) (by decide) hA hp hz
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using hy0)
    (by simpa only [Nat.reduceMul,Nat.reduceAdd] using he0) hy1
  rw [hAlow,hAeq] at he1
  have hdelay := one_six_high_delay_lower b B p z m hb hB hp hz hm hy2 he1
  omega

private theorem actual_one_six_high_low_fourth_impossible
    (t L b V : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hb : b<2) (hV : V≤6)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,6,13+b,V]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.getD 0 0) hp
  change columnSum d L 0=1 at hhead
  obtain ⟨e,K,he,hw,hmap,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t L d ht (by omega) hd hhead
  have ha := canonical_admissible _ _ _ he
  have hKL : K+1=L := by simpa [nextWidth,hg] using hw
  have hip := (image_four (columnSum e K) K L d (by omega) hmap).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 6 (13+b) V
    (by decide) (by decide) (columnSum e K) K ha (by omega) hg hip
  exact one_six_high_low_fourth_growing_impossible
    b V hb hV (segment (columnSum e K) 1 3) htail


theorem actual_ten_thirteen_seven_family_impossible
    (t L b c r : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hb : b<2) (hc : c<2) (hr : r<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,13,7+9*b,3+c+9*r]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_hn,hno⟩ :=
    actual_nongrowing_four_relation t L 10 13 (7+9*b) (3+c+9*r) d
      hL hd hp
      (by
        intro q N hq hN hip
        exact ten_thirteen_forward_nongrowing
          (7+9*b) (3+c+9*r) q N hq hN hip)
  subst K
  obtain ⟨D,hep,hD⟩ := ten_thirteen_seven_nongrowing_source
    b c r hb hc hr (wordPrefix (columnSum e L) 4) hno
  obtain ⟨f,K,hf,hKL,_hwf,_hmapf,_hnf,hnof⟩ :=
    actual_nongrowing_four_relation (t-1) L 5 6 (13+5*b) D e
      hL he hep
      (by
        intro q N hq hN hip
        exact short_forward_nongrowing 5 [6,13+5*b,D]
          (by decide) (by decide) (five_six_high_growing_impossible b D)
          q N hq (by simpa only [List.length_cons,List.length_nil] using hN) hip)
  subst K
  obtain ⟨E,hfp,hE⟩ := five_six_high_nongrowing_source
    b c r D hb hc hr hD (wordPrefix (columnSum f L) 4) hnof
  obtain ⟨g,K,hg,hKL,_hwg,_hmapg,_hng,hnog⟩ :=
    actual_nongrowing_four_relation (t-1-1) L 2 13 (6+2*b) E f
      hL hf hfp
      (by
        intro q N hq hN hip
        exact short_forward_nongrowing 2 [13,6+2*b,E]
          (by decide) (by decide) (two_thirteen_growing_impossible b E)
          q N hq (by simpa only [List.length_cons,List.length_nil] using hN) hip)
  subst K
  obtain ⟨V,hgp,hV⟩ := two_thirteen_middle_nongrowing_source
    b c r E hb hc hr hE (wordPrefix (columnSum g L) 4) hnog
  exact actual_one_six_high_low_fourth_impossible
    (t-1-1-1) L b V g hL hb hV hg hgp


def BOneNongrowingUpperFirstPort
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingUpperSource t L j c n d ∧
  ∃ e K a b r s z,
    Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ r<2 ∧ s<2 ∧ z<2 ∧
    wordPrefix (columnSum e K) 5=
      [10,4+9*a,7+9*b,3+c+9*r,4+c+n+c*j*n+9*s] ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=a ∧
    DecimalDigits.carry (columnSum e K) 3=b ∧
    DecimalDigits.carry (columnSum e K) 4=r ∧
    DecimalDigits.carry (columnSum e K) 5=s ∧
    DecimalDigits.carry (columnSum e K) (K-1)=a ∧
    DecimalDigits.carry (columnSum e K) (K-2)=b ∧
    DecimalDigits.carry (columnSum e K) (K-3)=r ∧
    DecimalDigits.carry (columnSum e K) (K-4)=s ∧
    DecimalDigits.carry (columnSum e K) (K-5)=z ∧
    SevenColumn.carry (columnSum e K 4) z=s ∧ a=0

private theorem refine_nongrowing_upper_first_port
    (t L j c n : Nat) (d : Nat → Nat) (hc : c<2)
    (old : BOneNongrowingUpperSource t L j c n d) :
    BOneNongrowingUpperFirstPort t L j c n d := by
  have oldCopy := old
  obtain ⟨e,K,a,b,r,s,z,he,hK6,hKL,hw,hmap,hg,ha,hb,hr,hs,hz,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcarry⟩ := oldCopy
  have haZero : a=0 := by
    by_cases haZero : a=0
    · exact haZero
    · have haOne : a=1 := by omega
      have hp4 := congrArg (fun p : List Nat => p.take 4) hp
      change wordPrefix (columnSum e K) 4=
        [10,4+9*a,7+9*b,3+c+9*r] at hp4
      have hpBad : wordPrefix (columnSum e K) 4=
          [10,13,7+9*b,3+c+9*r] := by
        simpa only [haOne,Nat.mul_one,Nat.reduceAdd] using hp4
      exact False.elim (actual_ten_thirteen_seven_family_impossible
        (t-1) K b c r e (by omega) hb hc hr he hpBad)
  exact ⟨old,e,K,a,b,r,s,z,he,hK6,hKL,hw,hmap,hg,ha,hb,hr,hs,hz,hp,
    hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,hcarry,haZero⟩


def BOneNongrowingFirstPortEarlierHistory
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneNongrowingEarlierHistory t L j c n d ∧
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ c<2 ∧ n<2 ∧
  wordPrefix (columnSum d L) 4=[5,2,7,3+5*c] ∧
  BOneNongrowingFifthFrame j c n L (columnSum d L) ∧
  3≤t ∧ ∃ e f,
    SameNongrowingFourStep t L d e L
      [5,2,7,3+5*c] [2,11,3,1+3*c] ∧
    SameNongrowingFourStep (t-1) L e f L
      [2,11,3,1+3*c] [1,5,11,10+c] ∧
    columnSum e L 4+15*c=15+2*n+j*n ∧
    DecimalDigits.carry (columnSum e L) 5+c=1 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j*n=1 ∧
    columnSum f L 4=7+2*c+n+c*j*n ∧
    DecimalDigits.carry (columnSum f L) 5=c ∧
    DecimalDigits.carry (columnSum f L) (L-5)+2*c*j*n=c+j*n ∧
    BOneNongrowingUpperFirstPort (t-2) L j c n f

private theorem refine_nongrowing_first_port_earlier
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneNongrowingEarlierHistory t L j c n d) :
    BOneNongrowingFirstPortEarlierHistory t L j c n d := by
  have oldCopy := old
  obtain ⟨hd,hL,hj,hc,hn,hp,hframe,ht,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hupper⟩ := oldCopy
  have hnew := refine_nongrowing_upper_first_port (t-2) L j c n f hc hupper
  exact ⟨old,hd,hL,hj,hc,hn,hp,hframe,ht,e,f,
    he,hf,hefifth,hel,her,hffifth,hfl,hfr,hnew⟩


def BOneFirstPortHistory (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  BOneBothEarlierHistory t L j c n d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K) ∧
      BOneNongrowingFirstPortEarlierHistory (t-1) K j c n e) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e))

theorem refine_bone_first_port_history
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneBothEarlierHistory t L j c n d) :
    BOneFirstPortHistory t L j c n d := by
  have oldCopy := old
  obtain ⟨e,K,he,hK6,ht,hw,hcols,hmodes⟩ := oldCopy
  refine ⟨old,e,K,he,hK6,ht,hw,hcols,?_⟩
  rcases hmodes with ⟨hng,hKL,hp,hframe,hearlier⟩ | hg
  · exact Or.inl ⟨hng,hKL,hp,hframe,
      refine_nongrowing_first_port_earlier (t-1) K j c n e hearlier⟩
  · exact Or.inr hg

theorem bone_first_port_preserves_both_earlier
    (t L j c n : Nat) (d : Nat → Nat)
    (history : BOneFirstPortHistory t L j c n d) :
    BOneBothEarlierHistory t L j c n d := history.1

end Actual196C2BOneNongrowingFirstPort

#print axioms Actual196C2BOneNongrowingFirstPort.actual_ten_thirteen_seven_family_impossible
#print axioms Actual196C2BOneNongrowingFirstPort.refine_bone_first_port_history
#print axioms Actual196C2BOneNongrowingFirstPort.bone_first_port_preserves_both_earlier
