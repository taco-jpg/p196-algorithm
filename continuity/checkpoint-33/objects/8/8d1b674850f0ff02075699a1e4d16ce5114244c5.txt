import Lean
import P196.Actual196C2BOneJZeroFirstGrowingEighthScalar
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
Narrow ninth-column arithmetic for the SAME selected E3 incoming chain.
The head-source balance is the accepted public balance. Four elementary
digit facts are referenced from the accepted scalar object without copies.
Both I7 alternatives and all remaining reverse ports are retained.
-/
namespace Actual196FirstGrowingFifteenEThreeNinthScalar

open SevenColumn
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeNinthAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingEighthScalar
    (`Actual196C2BOneJZeroFirstGrowingEighthScalar ++ n.getId)))

private theorem small_carry (x r : Nat) (h : x+r<10) :
    carry x r=0 := by
  change (x+r)/10=0
  omega

private theorem high_carry (x r : Nat)
    (hlo : 10≤x) (hhi : x≤18) (hr : r<2) :
    carry x r=1 := by
  change (x+r)/10=1
  omega

private theorem shifted_delay_lower (B z r : Nat)
    (hB : 1≤B) (hB8 : B≤8) (hz : z<2) (hr : r<2) :
    B-1≤lowDigit (B+9*z) r := by
  have hzCases : z=0 ∨ z=1 := by omega
  rcases hzCases with rfl | rfl
  · have hd := (eThreeNinthAccepted% small_column_digit) B r (by omega)
    simpa only [Nat.mul_zero,Nat.add_zero,hd] using
      (show B-1≤B+r by omega)
  · have hd := (eThreeNinthAccepted% high_column_digit) (B+9) r
      (by omega) (by omega) hr
    simpa only [Nat.mul_one] using (show B-1≤lowDigit (B+9) r by
      rw [hd]
      omega)

private theorem zero_delayed_fields (B z r : Nat)
    (hB : 1≤B) (hB8 : B≤8) (hz : z<2) (hr : r<2)
    (hzero : lowDigit (B+9*z) r=0) :
    B=1 ∧ z=1 ∧ r=0 := by
  have hl := shifted_delay_lower B z r hB hB8 hz hr
  have hB1 : B=1 := by omega
  subst B
  have hzCases : z=0 ∨ z=1 := by omega
  rcases hzCases with hz0 | hz1
  · rw [hz0] at hzero
    have hd := (eThreeNinthAccepted% small_column_digit) 1 r (by omega)
    simp only [Nat.mul_zero,Nat.add_zero,hd] at hzero
    omega
  · have hr0 : r=0 := by
      rw [hz1] at hzero
      change lowDigit 10 r=0 at hzero
      have hd := (eThreeNinthAccepted% high_column_digit) 10 r
        (by decide) (by decide) hr
      rw [hd] at hzero
      omega
    exact ⟨rfl,hz1,hr0⟩

private theorem zero_next_fields (x n : Nat)
    (hx : x≤18)
    (hd : lowDigit x 1=0) (hc : carry x n=0) :
    x=9 ∧ n=0 := by
  change (x+1)%10=0 at hd
  have hx9 : x=9 := by omega
  have hn0 : n=0 := by
    rw [hx9] at hc
    change (9+n)/10=0 at hc
    omega
  exact ⟨hx9,hn0⟩

theorem e_three_head_ninth_fields
    (A B p x z r y n q : Nat)
    (hB : 1≤B) (hB8 : B≤8)
    (hp : p<2) (hx : x<19) (hz : z<2) (hr : r<2)
    (hy : y≤18)
    (hprevious : carry (A+9*p) z=p)
    (hem : A+B=lowDigit x p+lowDigit (A+9*p) z)
    (hreverse : carry x r=z)
    (hnext : q=lowDigit y (carry x p)+lowDigit x r)
    (hnextReverse : carry y n=r) :
    x=B+9*z ∧ carry x p=z ∧ B-1≤q ∧
      (q=0 → B=1 ∧ z=1 ∧ x=10 ∧ y=9 ∧ r=0 ∧ n=0) := by
  obtain ⟨hshape,hlower⟩ :=
    growing_source_balance A B p x z r hB hB8 hp hx hz hr
      hprevious hem hreverse
  rw [hlower] at hnext
  have hdelay := shifted_delay_lower B z r hB hB8 hz hr
  have hbound : B-1≤q := by
    rw [hshape] at hnext
    omega
  have hzero : q=0 → B=1 ∧ z=1 ∧ x=10 ∧ y=9 ∧ r=0 ∧ n=0 := by
    intro hq0
    have hd0 : lowDigit (B+9*z) r=0 := by
      rw [hshape] at hnext
      omega
    obtain ⟨hB1,hz1,hr0⟩ := zero_delayed_fields B z r hB hB8 hz hr hd0
    have hx10 : x=10 := by omega
    have hdy : lowDigit y 1=0 := by
      rw [hx10,hz1,hr0] at hnext
      change q=lowDigit y 1+0 at hnext
      omega
    have hcy : carry y n=0 := by simpa only [hr0] using hnextReverse
    obtain ⟨hy9,hn0⟩ := zero_next_fields y n hy hdy hcy
    exact ⟨hB1,hz1,hx10,hy9,hr0,hn0⟩
  exact ⟨hshape,hlower,hbound,hzero⟩

private theorem seven_delayed_middle_bounds (q j r : Nat)
    (hr : r<2) (hem : j=lowDigit q 0+lowDigit 7 r) :
    7≤j ∧ j≤17 := by
  have hd := (eThreeNinthAccepted% small_column_digit) 7 r (by omega)
  have hq : lowDigit q 0≤9 := by unfold lowDigit; omega
  rw [hd] at hem
  omega

theorem e_three_ten_ninth_fields
    (q j i qr jr jn ir : Nat)
    (hqr : qr<2) (hjr : jr<2) (hjn : jn<2) (hir : ir<2)
    (hQJ : j=lowDigit q 0+lowDigit 7 qr)
    (hJI : i=lowDigit j 1+lowDigit 12 jr)
    (hJreverse : carry j jn=jr) (hIreverse : carry i ir=1) :
    9≤i ∧ i≤11 ∧
      ((j=i-3 ∧ jr=0 ∧ 7≤j ∧ j≤8) ∨
       (j=i+6 ∧ jr=1 ∧ 15≤j ∧ j≤17)) := by
  obtain ⟨hj7,hj17⟩ := seven_delayed_middle_bounds q j qr hqr hQJ
  have hi9 := (eThreeNinthAccepted% reverse_one_lower) i ir hir hIreverse
  have hd12 := (eThreeNinthAccepted% high_column_digit) 12 jr
    (by decide) (by decide) hjr
  by_cases hsmall : j≤8
  · have hcz := small_carry j jn (by omega)
    have hjr0 : jr=0 := hJreverse.symm.trans hcz
    have hdj := (eThreeNinthAccepted% small_column_digit) j 1 (by omega)
    rw [hdj,hd12] at hJI
    exact ⟨hi9,by omega,Or.inl ⟨by omega,hjr0,hj7,hsmall⟩⟩
  · by_cases hj9 : j=9
    · rw [hj9,hd12] at hJI
      change i=0+(12+jr-10) at hJI
      omega
    · have hj10 : 10≤j := by omega
      have hco := high_carry j jn hj10 (by omega) hjn
      have hjr1 : jr=1 := hJreverse.symm.trans hco
      have hdj := (eThreeNinthAccepted% high_column_digit) j 1
        hj10 (by omega) (by decide)
      rw [hdj,hd12] at hJI
      exact ⟨hi9,by omega,Or.inr ⟨by omega,hjr1,by omega,hj17⟩⟩

private theorem eight_delayed_middle_fields (q j qr qn : Nat)
    (hq : 1≤q) (hq18 : q≤18) (hqr : qr<2) (hqn : qn<2)
    (hQreverse : carry q qn=qr)
    (hQJ : j=lowDigit q 0+lowDigit 8 qr) :
    9≤j ∧ j≤18 ∧ (j≤14 → q=j-8+9*qr) := by
  have hd8 := (eThreeNinthAccepted% small_column_digit) 8 qr (by omega)
  have hdqBound : lowDigit q 0≤9 := by unfold lowDigit; omega
  have hj18 : j≤18 := by rw [hd8] at hQJ; omega
  by_cases hsmall : q<10
  · have hdq := (eThreeNinthAccepted% small_column_digit) q 0 (by omega)
    rw [hdq,hd8] at hQJ
    have hj9 : 9≤j := by omega
    refine ⟨hj9,hj18,?_⟩
    intro hj14
    have hq6 : q≤6 := by omega
    have hcz := small_carry q qn (by omega)
    have hqr0 : qr=0 := hQreverse.symm.trans hcz
    omega
  · have hq10 : 10≤q := by omega
    have hco := high_carry q qn hq10 hq18 hqn
    have hqr1 : qr=1 := hQreverse.symm.trans hco
    have hdq := (eThreeNinthAccepted% high_column_digit) q 0
      hq10 hq18 (by decide)
    rw [hdq,hd8] at hQJ
    exact ⟨by omega,hj18,fun _ => by omega⟩

theorem e_three_eleven_ninth_fields
    (q j i qr qn jr jn ir : Nat)
    (hq : 1≤q) (hq18 : q≤18)
    (hqr : qr<2) (hqn : qn<2) (hjr : jr<2) (hjn : jn<2)
    (hQreverse : carry q qn=qr)
    (hQJ : j=lowDigit q 0+lowDigit 8 qr)
    (hJI : i=lowDigit j 1+lowDigit 13 jr)
    (hJreverse : carry j jn=jr) (hIreverse : carry i ir=0) :
    9≤j ∧ j≤14 ∧ q=j-8+9*qr ∧ 3≤i ∧ i≤9 ∧
      ((j=9 ∧ i=3+jr) ∨
       (10≤j ∧ jr=1 ∧ i=j-5)) := by
  obtain ⟨hj9,hj18,hqshape⟩ :=
    eight_delayed_middle_fields q j qr qn hq hq18 hqr hqn hQreverse hQJ
  have hi9 := (eThreeNinthAccepted% reverse_zero_upper) i ir hIreverse
  have hd13 := (eThreeNinthAccepted% high_column_digit) 13 jr
    (by decide) (by decide) hjr
  by_cases hjIs9 : j=9
  · rw [hjIs9,hd13] at hJI
    change i=0+(13+jr-10) at hJI
    have hieq : i=3+jr := by omega
    exact ⟨hj9,by omega,hqshape (by omega),by omega,hi9,
      Or.inl ⟨hjIs9,hieq⟩⟩
  · have hj10 : 10≤j := by omega
    have hco := high_carry j jn hj10 hj18 hjn
    have hjr1 : jr=1 := hJreverse.symm.trans hco
    have hdj := (eThreeNinthAccepted% high_column_digit) j 1
      hj10 hj18 (by decide)
    rw [hdj,hd13] at hJI
    have hieq : i=j-5 := by omega
    have hj14 : j≤14 := by omega
    exact ⟨hj9,hj14,hqshape hj14,by omega,hi9,
      Or.inr ⟨hj10,hjr1,hieq⟩⟩

private theorem ten_nongrowing_first_fields (i h ir : Nat)
    (hi9 : 9≤i) (hi11 : i≤11) (hir : ir<2)
    (hIreverse : carry i ir=1)
    (hIH : h=lowDigit i 1+lowDigit i ir) :
    (i=9 ∧ ir=1 ∧ h=0) ∨
    (i=10 ∧ h=1+ir) ∨
    (i=11 ∧ h=3+ir) := by
  have hiCases : i=9 ∨ i=10 ∨ i=11 := by omega
  rcases hiCases with hi | hi | hi
  · have hir1 : ir=1 := by
      rw [hi] at hIreverse
      change (9+ir)/10=1 at hIreverse
      omega
    have hh0 : h=0 := by
      rw [hi,hir1] at hIH
      exact hIH
    exact Or.inl ⟨hi,hir1,hh0⟩
  · have hd1 := (eThreeNinthAccepted% high_column_digit) i 1
      (by omega) (by omega) (by decide)
    have hdir := (eThreeNinthAccepted% high_column_digit) i ir
      (by omega) (by omega) hir
    rw [hd1,hdir] at hIH
    exact Or.inr (Or.inl ⟨hi,by omega⟩)
  · have hd1 := (eThreeNinthAccepted% high_column_digit) i 1
      (by omega) (by omega) (by decide)
    have hdir := (eThreeNinthAccepted% high_column_digit) i ir
      (by omega) (by omega) hir
    rw [hd1,hdir] at hIH
    exact Or.inr (Or.inr ⟨hi,by omega⟩)

theorem e_three_ten_nongrowing_ninth_fields
    (i h g ir hr gr oldgr : Nat)
    (hi9 : 9≤i) (hi11 : i≤11)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hIreverse : carry i ir=1)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGreverse : carry g gr=oldgr) :
    h≤4 ∧ g≤9 ∧
      ((i=9 ∧ ir=1 ∧ h=0) ∨
       (i=10 ∧ h=1+ir) ∨
       (i=11 ∧ h=3+ir)) ∧
      (oldgr=1 → i=11 ∧ ir=1 ∧ h=4 ∧ hr=1 ∧ g=9 ∧ gr=1) := by
  have hshape := ten_nongrowing_first_fields i h ir hi9 hi11 hir hIreverse hIH
  have hh4 : h≤4 := by rcases hshape with hh | hh | hh <;> omega
  have hd0 := (eThreeNinthAccepted% small_column_digit) h 0 (by omega)
  have hdr := (eThreeNinthAccepted% small_column_digit) h hr (by omega)
  rw [hd0,hdr] at hHG
  have hg9 : g≤9 := by omega
  have hpositive : oldgr=1 → i=11 ∧ ir=1 ∧ h=4 ∧ hr=1 ∧ g=9 ∧ gr=1 := by
    intro hold1
    have hgo : carry g gr=1 := hGreverse.trans hold1
    have hglo := (eThreeNinthAccepted% reverse_one_lower) g gr hgr hgo
    have hgeq : g=9 := by omega
    have hgr1 : gr=1 := by
      rw [hgeq] at hgo
      change (9+gr)/10=1 at hgo
      omega
    have hheq : h=4 := by omega
    have hhr1 : hr=1 := by omega
    have hii : i=11 ∧ ir=1 := by
      rcases hshape with hh | hh | hh <;> omega
    exact ⟨hii.1,hii.2,hheq,hhr1,hgeq,hgr1⟩
  exact ⟨hh4,hg9,hshape,hpositive⟩

#print axioms e_three_head_ninth_fields
#print axioms e_three_ten_ninth_fields
#print axioms e_three_eleven_ninth_fields
#print axioms e_three_ten_nongrowing_ninth_fields

end Actual196FirstGrowingFifteenEThreeNinthScalar
