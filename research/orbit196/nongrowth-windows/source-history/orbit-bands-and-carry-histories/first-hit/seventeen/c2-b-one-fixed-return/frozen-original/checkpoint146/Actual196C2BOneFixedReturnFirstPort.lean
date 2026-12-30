import P196.Actual196C2BOneNongrowingFirstPort

/-!
The actual fourth value seven in the ten-thirteen family is incompatible
with the retained nongrowing predecessor chain. The scalar seventeen
boundary keeps its emitted-nine alternative and is not excluded here.
The old first-port utilities are exact attributed private copies.
All original width guards are retained. Native verification is pending.
-/
namespace Actual196C2BOneFixedReturnFirstPort

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction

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

private theorem two_thirteen_growing_impossible
    (b E : Nat) (s : List Nat)
    (h : OverflowTail [13,6+2*b,E] s 11 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,_hA,hp,_hy0,he0,_tail0⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at he0
  omega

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

private theorem ten_thirteen_high_step_nongrowing_source
    (b c : Nat) (hb : b<2) (hc : c<2) (s : List Nat)
    (h : NoOverflow [10,13,7+9*b,7+10*c] s 0 0) :
    ∃ D, s=[5,6,13+5*b,D] ∧ D+10*b=13+5*c := by
  obtain ⟨A,B,C,D,p,q,z,m,hs,hA,hB,hC,hD,hp,hq,hz,hm,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 10 13 (7+9*b) (7+10*c) s h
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
  have hstep3 : D+10*b=13+5*c := by
    rw [hCeq] at hv3
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 ⊢
    <;> omega
  refine ⟨D,?_,hstep3⟩
  simpa only [hCeq] using hs

private theorem five_six_high_step_nongrowing_source
    (b c D : Nat) (hb : b<2) (hc : c<2)
    (hD : D+10*b=13+5*c)
    (s : List Nat) (h : NoOverflow [5,6,13+5*b,D] s 0 0) :
    ∃ F, s=[2,13,6+2*b,F] ∧ F=6+3*c+5*b := by
  obtain ⟨A,B,C,F,p,q,z,m,hs,hA,hB,hC,hF,hp,hq,hz,hm,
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
  have hstep3 : F=6+3*c+5*b := by
    rw [hCeq] at hv3
    rw [hzb] at hy3
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 hD ⊢
    <;> omega
  refine ⟨F,?_,hstep3⟩
  simpa only [hCeq] using hs

private theorem two_thirteen_high_step_nongrowing_source
    (b c F : Nat) (hb : b<2) (hc : c<2)
    (hF : F=6+3*c+5*b)
    (s : List Nat) (h : NoOverflow [2,13,6+2*b,F] s 0 0) :
    ∃ V, s=[1,6,13+b,V] ∧ (V≤6 ∨ (b=0 ∧ c=1 ∧ V=9)) := by
  obtain ⟨A,B,C,V,p,q,z,m,hs,hA,hB,hC,hV,hp,hq,hz,hm,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 13 (6+2*b) F s h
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
  have hstep3 : V≤6 ∨ (b=0 ∧ c=1 ∧ V=9) := by
    rw [hCeq] at hv3
    rw [hz0] at hy3
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    <;> rcases (show c=0 ∨ c=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 hF ⊢
    <;> omega
  refine ⟨V,?_,hstep3⟩
  simpa only [hCeq] using hs

theorem actual_ten_thirteen_seven_impossible
    (t L b : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,13,7+9*b,7]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_hn,hno⟩ :=
    actual_nongrowing_four_relation t L 10 13 (7+9*b) 7 d
      hL hd hp
      (by
        intro q N hq hN hip
        exact ten_thirteen_forward_nongrowing
          (7+9*b) 7 q N hq hN hip)
  subst K
  obtain ⟨D,hep,hD⟩ := ten_thirteen_high_step_nongrowing_source
    b 0 hb (by decide) (wordPrefix (columnSum e L) 4) hno
  obtain ⟨f,K,hf,hKL,_hwf,_hmapf,_hnf,hnof⟩ :=
    actual_nongrowing_four_relation (t-1) L 5 6 (13+5*b) D e
      hL he hep
      (by
        intro q N hq hN hip
        exact short_forward_nongrowing 5 [6,13+5*b,D]
          (by decide) (by decide) (five_six_high_growing_impossible b D)
          q N hq (by simpa only [List.length_cons,List.length_nil] using hN) hip)
  subst K
  obtain ⟨F,hfp,hF⟩ := five_six_high_step_nongrowing_source
    b 0 D hb (by decide) hD (wordPrefix (columnSum f L) 4) hnof
  obtain ⟨g,K,hg,hKL,_hwg,_hmapg,_hng,hnog⟩ :=
    actual_nongrowing_four_relation (t-1-1) L 2 13 (6+2*b) F f
      hL hf hfp
      (by
        intro q N hq hN hip
        exact short_forward_nongrowing 2 [13,6+2*b,F]
          (by decide) (by decide) (two_thirteen_growing_impossible b F)
          q N hq (by simpa only [List.length_cons,List.length_nil] using hN) hip)
  subst K
  obtain ⟨V,hgp,hcases⟩ := two_thirteen_high_step_nongrowing_source
    b 0 F hb (by decide) hF (wordPrefix (columnSum g L) 4) hnog
  have hV : V≤6 := by
    rcases hcases with h | h
    · exact h
    · omega
  exact actual_one_six_high_low_fourth_impossible
    (t-1-1-1) L b V g hL hb hV hg hgp

#print axioms actual_ten_thirteen_seven_impossible

end Actual196C2BOneFixedReturnFirstPort
