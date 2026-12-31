import P196.Actual196FirstGrowingFifteenETwoHeadMiddle
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
Continue the SAME E2/head18 join through the next ancestor coefficient.
All three original c/d cases remain. The q8=15 arm retains its source-nine
boundary and obtains the target reverse port from the accepted finite-tail API.
-/
namespace Actual196FirstGrowingFifteenETwoHeadTail

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenETwoCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenETwoHeadMiddle
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FifteenHeadSeventhCases (c d : Nat) (r : Nat → Nat) (m : Nat) : Prop :=
  (c=0 ∧ d=0 ∧ r 7=3+9*m) ∨
  (c=0 ∧ d=1 ∧ r 7=1+9*m) ∨
  (c=1 ∧ d=0 ∧ r 7=5+9*m)

def FifteenHeadLowNinthCases (c d : Nat) (r : Nat → Nat) (ell : Nat) : Prop :=
  (c=0 ∧ d=0 ∧ r 8=3+9*ell) ∨
  (c=0 ∧ d=1 ∧ r 8=5+9*ell) ∨
  (c=1 ∧ d=0 ∧ r 8=1+9*ell)

private theorem fifteen_reverse_one (m : Nat) (hm : m<2) :
    SevenColumn.carry 15 m=1 := by
  unfold SevenColumn.carry
  omega

private theorem six_under_thirteen (u X : Nat)
    (hx : X=6+9*u) (hupp : X≤13) : u=0 ∧ X=6 := by
  have hu0 : u=0 := by omega
  exact ⟨hu0,by simpa only [hu0,Nat.mul_zero,Nat.add_zero] using hx⟩

private theorem fifteen_edge (m ell X : Nat)
    (hm : m<2) (hell : ell<2) (hX : X<19)
    (he : 15=SevenColumn.lowDigit X m+
      SevenColumn.lowDigit (5+9*m) ell) :
    m=0 ∧ ell=1 ∧ X=9 := by
  have hmcase : m=0 ∨ m=1 := by omega
  have hecase : ell=0 ∨ ell=1 := by omega
  rcases hmcase with rfl | rfl <;> rcases hecase with rfl | rfl
  · change 15=X%10+5 at he
    have hmod : X%10<10 := Nat.mod_lt X (by decide)
    exact False.elim (by omega)
  · change 15=X%10+6 at he
    have hdecomp := Nat.mod_add_div X 10
    have hX9 : X=9 := by omega
    exact ⟨rfl,rfl,hX9⟩
  · change 15=(X+1)%10+4 at he
    have hmod : (X+1)%10<10 := Nat.mod_lt (X+1) (by decide)
    exact False.elim (by omega)
  · change 15=(X+1)%10+5 at he
    have hmod : (X+1)%10<10 := Nat.mod_lt (X+1) (by decide)
    exact False.elim (by omega)

private theorem nine_reverse_one (rho : Nat) (hrho : rho<2)
    (hc : SevenColumn.carry 9 rho=1) : rho=1 := by
  unfold SevenColumn.carry at hc
  omega

private theorem seventh_upper (c d m : Nat) (r : Nat → Nat)
    (hm : m<2) (hs : FifteenHeadSeventhCases c d r m) : r 7≤14 := by
  rcases hs with hs | hs | hs
  · obtain ⟨_hc,_hd,he⟩ := hs
    omega
  · obtain ⟨_hc,_hd,he⟩ := hs
    omega
  · obtain ⟨_hc,_hd,he⟩ := hs
    omega

private theorem ancestor_width_nine (R : Nat) (r : Nat → Nat)
    (hR : 8≤R) (hr : Admissible R r)
    (hzero : r 0=18) (hseven : r 7≤14) : 9≤R := by
  by_cases hR9 : 9≤R
  · exact hR9
  · have hR8 : R=8 := by omega
    have href := hr.2.2.2.1 0 (by omega)
    rw [hR8] at href
    change r 0=r 7 at href
    omega

private theorem ancestor_seventh_fields
    (R K S L : Nat) (r q j I : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (head : FifteenHeadEighteenNextFrame R K S L r q j I
      a b c d e f g h x y z v w n)
    (hq7 : q 7=7) :
    DecimalDigits.carry r 8=DecimalDigits.carry r (R-7) ∧
    FifteenHeadSeventhCases c d r (DecimalDigits.carry r (R-7)) := by
  have ht := head.previous_ancestor
  have hi := head.previous_incoming
  let m := DecimalDigits.carry r (R-7)
  let ell := DecimalDigits.carry r (R-8)
  have hm : m<2 := Nat.lt_succ_of_le
    (DecimalDigits.carry_bounded r R ht.source_admissible.2.2.1
      (R-7) (Nat.sub_le R 7))
  have hell : ell<2 := Nat.lt_succ_of_le
    (DecimalDigits.carry_bounded r R ht.source_admissible.2.2.1
      (R-8) (Nat.sub_le R 8))
  have h6R : 6<R := Nat.lt_of_lt_of_le (by decide : 6<8) head.ancestor_width
  have h7R : 7<R := Nat.lt_of_lt_of_le (by decide : 7<8) head.ancestor_width
  have h7K : 7<K := Nat.lt_of_lt_of_le (by decide : 7<8) hi.source_width
  have hr6 := (fifteenHeadFrame% reverse_frame) r R 6 ht.source_admissible h6R
  change SevenColumn.carry (r 6) m=DecimalDigits.carry r (R-6) at hr6
  rw [ht.reverse_six] at hr6
  have hr7 := (fifteenHeadFrame% reverse_frame) r R 7 ht.source_admissible h7R
  change SevenColumn.carry (r 7) ell=m at hr7
  have hem := (fifteenHeadFrame% growing_emission)
    r R 7 ht.source_admissible h7R (by decide) ht.growing
  rw [ht.columns 7 h7K,hq7] at hem
  change 7=SevenColumn.lowDigit (r 7) (DecimalDigits.carry r 7)+
    SevenColumn.lowDigit (r 6) m at hem
  have hsum : r 7<19 := Nat.lt_succ_of_le (ht.source_admissible.2.2.1 7 h7R)
  rcases head.ancestor_alternatives with h00 | h01 | h10
  · obtain ⟨hc,hd,h6,hl7⟩ := h00
    have hprev : SevenColumn.carry (4+9*n) m=n := by
      rw [←h6]
      exact hr6
    have he : 4+3=SevenColumn.lowDigit (r 7) n+
        SevenColumn.lowDigit (4+9*n) m := by
      simpa only [hl7,h6] using hem
    obtain ⟨hv,hl⟩ := growing_source_balance 4 3 n (r 7) m ell
      (by decide) (by decide) ht.n_bit hsum hm hell hprev he hr7
    have hl8 : DecimalDigits.carry r 8=m := by
      change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=m
      rw [hl7]
      exact hl
    exact ⟨hl8,Or.inl ⟨hc,hd,hv⟩⟩
  · obtain ⟨hc,hd,h6,hl7⟩ := h01
    have hprev : SevenColumn.carry (6+9*1) m=1 := fifteen_reverse_one m hm
    have he : 6+1=SevenColumn.lowDigit (r 7) 1+
        SevenColumn.lowDigit (6+9*1) m := by
      simpa only [hl7,h6] using hem
    obtain ⟨hv,hl⟩ := growing_source_balance 6 1 1 (r 7) m ell
      (by decide) (by decide) (by decide) hsum hm hell hprev he hr7
    have hl8 : DecimalDigits.carry r 8=m := by
      change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=m
      rw [hl7]
      exact hl
    exact ⟨hl8,Or.inr (Or.inl ⟨hc,hd,hv⟩)⟩
  · obtain ⟨hc,hd,h6,hl7⟩ := h10
    have hprev : SevenColumn.carry (2+9*n) m=n := by
      rw [←h6]
      exact hr6
    have he : 2+5=SevenColumn.lowDigit (r 7) n+
        SevenColumn.lowDigit (2+9*n) m := by
      simpa only [hl7,h6] using hem
    obtain ⟨hv,hl⟩ := growing_source_balance 2 5 n (r 7) m ell
      (by decide) (by decide) ht.n_bit hsum hm hell hprev he hr7
    have hl8 : DecimalDigits.carry r 8=m := by
      change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=m
      rw [hl7]
      exact hl
    exact ⟨hl8,Or.inr (Or.inr ⟨hc,hd,hv⟩)⟩

structure FifteenETwoHeadTailFrame
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat) : Prop where
  previous : FifteenETwoHeadMiddleFrame R K S L N M V
    r q j I H G F E A P C a b c d e f g h x y z v w n
  ancestor_width : 9≤R
  ancestor_lower_eight : DecimalDigits.carry r 8=DecimalDigits.carry r (R-7)
  ancestor_seventh_cases :
    FifteenHeadSeventhCases c d r (DecimalDigits.carry r (R-7))
  first_case_low : c=0 → q 8=6 ∧ DecimalDigits.carry q (K-8)=0
  ancestor_low_case : q 8=6 →
    FifteenHeadLowNinthCases c d r (DecimalDigits.carry r (R-8)) ∧
    DecimalDigits.carry r 9=DecimalDigits.carry r (R-8)
  ancestor_high_case : q 8=15 →
    c=1 ∧ d=0 ∧ r 7=5 ∧ r 8=9 ∧
    DecimalDigits.carry r 8=0 ∧ DecimalDigits.carry r 9=0 ∧
    DecimalDigits.carry r (R-8)=1 ∧ DecimalDigits.carry r (R-9)=1 ∧
    DecimalDigits.carry q (K-9)=0

theorem refine_fifteen_e_two_head_tail
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (middle : FifteenETwoHeadMiddleFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n) :
    FifteenETwoHeadTailFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n := by
  have head := middle.previous_head
  have ht := head.previous_ancestor
  have hi := head.previous_incoming
  obtain ⟨hl8,hcases⟩ := ancestor_seventh_fields R K S L r q j I
    a b c d e f g h x y z v w n head middle.source_seven
  let m := DecimalDigits.carry r (R-7)
  let ell := DecimalDigits.carry r (R-8)
  let rho := DecimalDigits.carry r (R-9)
  have hm : m<2 := Nat.lt_succ_of_le
    (DecimalDigits.carry_bounded r R ht.source_admissible.2.2.1
      (R-7) (Nat.sub_le R 7))
  have hell : ell<2 := Nat.lt_succ_of_le
    (DecimalDigits.carry_bounded r R ht.source_admissible.2.2.1
      (R-8) (Nat.sub_le R 8))
  have hrho : rho<2 := Nat.lt_succ_of_le
    (DecimalDigits.carry_bounded r R ht.source_admissible.2.2.1
      (R-9) (Nat.sub_le R 9))
  have hzero : r 0=18 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) ht.first_four
  have hR9 := ancestor_width_nine R r head.ancestor_width ht.source_admissible
    hzero (seventh_upper c d m r hm hcases)
  have h7R : 7<R := Nat.lt_of_lt_of_le (by decide : 7<9) hR9
  have h8R : 8<R := Nat.lt_of_lt_of_le (by decide : 8<9) hR9
  have h8K : 8<K := Nat.lt_of_lt_of_le (by decide : 8<9) middle.source_width
  have hr7 := (fifteenHeadFrame% reverse_frame) r R 7 ht.source_admissible h7R
  change SevenColumn.carry (r 7) ell=m at hr7
  have hr8 := (fifteenHeadFrame% reverse_frame) r R 8 ht.source_admissible h8R
  change SevenColumn.carry (r 8) rho=ell at hr8
  have hem8 := (fifteenHeadFrame% growing_emission)
    r R 8 ht.source_admissible h8R (by decide) ht.growing
  rw [ht.columns 8 h8K,hl8] at hem8
  change q 8=SevenColumn.lowDigit (r 8) m+
    SevenColumn.lowDigit (r 7) ell at hem8
  have hsum : r 8<19 := Nat.lt_succ_of_le (ht.source_admissible.2.2.1 8 h8R)
  obtain ⟨u,_hu,hqu,hq8,_hlq9⟩ := middle.source_ninth_cases
  have hfirst : c=0 → q 8=6 ∧ DecimalDigits.carry q (K-8)=0 := by
    intro hc0
    rcases hcases with hs | hs | hs
    · obtain ⟨_hc,hd,h7⟩ := hs
      have hprev : SevenColumn.carry (3+9*m) ell=m := by
        rw [←h7]
        exact hr7
      have he : q 8=SevenColumn.lowDigit (r 8) m+
          SevenColumn.lowDigit (3+9*m) ell := by
        simpa only [h7] using hem8
      have hb := growing_output_bounds 3 m (q 8) (r 8) ell hm hell hprev he
      obtain ⟨hu0,hq6⟩ := six_under_thirteen u (q 8) hq8 hb.2
      have _hd_preserved := hd
      exact ⟨hq6,hqu.trans hu0⟩
    · obtain ⟨_hc,hd,h7⟩ := hs
      have hprev : SevenColumn.carry (1+9*m) ell=m := by
        rw [←h7]
        exact hr7
      have he : q 8=SevenColumn.lowDigit (r 8) m+
          SevenColumn.lowDigit (1+9*m) ell := by
        simpa only [h7] using hem8
      have hb := growing_output_bounds 1 m (q 8) (r 8) ell hm hell hprev he
      obtain ⟨hu0,hq6⟩ := six_under_thirteen u (q 8) hq8
        (Nat.le_trans hb.2 (by decide : 11≤13))
      have _hd_preserved := hd
      exact ⟨hq6,hqu.trans hu0⟩
    · obtain ⟨hc1,_hd,_h7⟩ := hs
      exact False.elim ((by decide : (0:Nat)≠1) (hc0.symm.trans hc1))
  have hlow : q 8=6 →
      FifteenHeadLowNinthCases c d r ell ∧ DecimalDigits.carry r 9=ell := by
    intro hq6
    rcases hcases with hs | hs | hs
    · obtain ⟨hc,hd,h7⟩ := hs
      have hprev : SevenColumn.carry (3+9*m) ell=m := by
        rw [←h7]
        exact hr7
      have he : 3+3=SevenColumn.lowDigit (r 8) m+
          SevenColumn.lowDigit (3+9*m) ell := by
        simpa only [hq6,h7] using hem8
      obtain ⟨hv,hl⟩ := growing_source_balance 3 3 m (r 8) ell rho
        (by decide) (by decide) hm hsum hell hrho hprev he hr8
      have hl9 : DecimalDigits.carry r 9=ell := by
        change SevenColumn.carry (r 8) (DecimalDigits.carry r 8)=ell
        rw [hl8]
        exact hl
      exact ⟨Or.inl ⟨hc,hd,hv⟩,hl9⟩
    · obtain ⟨hc,hd,h7⟩ := hs
      have hprev : SevenColumn.carry (1+9*m) ell=m := by
        rw [←h7]
        exact hr7
      have he : 1+5=SevenColumn.lowDigit (r 8) m+
          SevenColumn.lowDigit (1+9*m) ell := by
        simpa only [hq6,h7] using hem8
      obtain ⟨hv,hl⟩ := growing_source_balance 1 5 m (r 8) ell rho
        (by decide) (by decide) hm hsum hell hrho hprev he hr8
      have hl9 : DecimalDigits.carry r 9=ell := by
        change SevenColumn.carry (r 8) (DecimalDigits.carry r 8)=ell
        rw [hl8]
        exact hl
      exact ⟨Or.inr (Or.inl ⟨hc,hd,hv⟩),hl9⟩
    · obtain ⟨hc,hd,h7⟩ := hs
      have hprev : SevenColumn.carry (5+9*m) ell=m := by
        rw [←h7]
        exact hr7
      have he : 5+1=SevenColumn.lowDigit (r 8) m+
          SevenColumn.lowDigit (5+9*m) ell := by
        simpa only [hq6,h7] using hem8
      obtain ⟨hv,hl⟩ := growing_source_balance 5 1 m (r 8) ell rho
        (by decide) (by decide) hm hsum hell hrho hprev he hr8
      have hl9 : DecimalDigits.carry r 9=ell := by
        change SevenColumn.carry (r 8) (DecimalDigits.carry r 8)=ell
        rw [hl8]
        exact hl
      exact ⟨Or.inr (Or.inr ⟨hc,hd,hv⟩),hl9⟩
  have hhigh : q 8=15 →
      c=1 ∧ d=0 ∧ r 7=5 ∧ r 8=9 ∧
      DecimalDigits.carry r 8=0 ∧ DecimalDigits.carry r 9=0 ∧
      DecimalDigits.carry r (R-8)=1 ∧ DecimalDigits.carry r (R-9)=1 ∧
      DecimalDigits.carry q (K-9)=0 := by
    intro hq15
    rcases hcases with hs | hs | hs
    · obtain ⟨hc,_hd,_h7⟩ := hs
      have hf : (6:Nat)=15 := (hfirst hc).1.symm.trans hq15
      exact False.elim ((by decide : (6:Nat)≠15) hf)
    · obtain ⟨hc,_hd,_h7⟩ := hs
      have hf : (6:Nat)=15 := (hfirst hc).1.symm.trans hq15
      exact False.elim ((by decide : (6:Nat)≠15) hf)
    · obtain ⟨hc,hd,h7⟩ := hs
      have he : 15=SevenColumn.lowDigit (r 8) m+
          SevenColumn.lowDigit (5+9*m) ell := by
        simpa only [hq15,h7] using hem8
      obtain ⟨hm0,hell1,h8⟩ := fifteen_edge m ell (r 8) hm hell hsum he
      have hr7five : r 7=5 := by
        change r 7=5+9*m at h7
        simpa only [hm0,Nat.mul_zero,Nat.add_zero] using h7
      have hlr8 : DecimalDigits.carry r 8=0 := hl8.trans hm0
      have hlr9 : DecimalDigits.carry r 9=0 := by
        change (r 8+DecimalDigits.carry r 8)/10=0
        rw [h8,hlr8]
      have hreverse9 : DecimalDigits.carry r (R-9)=1 := by
        apply nine_reverse_one rho hrho
        simpa only [h8,hell1] using hr8
      have hqback :=
        P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
          r q R K 8 ht.source_admissible hi.q_admissible ht.width_step.symm
          h8R ht.growing ht.columns h8 hlr9 hreverse9
      exact ⟨hc,hd,hr7five,h8,hlr8,hlr9,hell1,hreverse9,hqback⟩
  exact {
    previous := middle
    ancestor_width := hR9
    ancestor_lower_eight := hl8
    ancestor_seventh_cases := hcases
    first_case_low := hfirst
    ancestor_low_case := hlow
    ancestor_high_case := hhigh }

theorem fifteen_e_two_head_tail_preserves
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (history : FifteenETwoHeadTailFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n) :
    FifteenETwoHeadMiddleFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n :=
  history.previous

#print axioms refine_fifteen_e_two_head_tail
#print axioms fifteen_e_two_head_tail_preserves

end Actual196FirstGrowingFifteenETwoHeadTail
