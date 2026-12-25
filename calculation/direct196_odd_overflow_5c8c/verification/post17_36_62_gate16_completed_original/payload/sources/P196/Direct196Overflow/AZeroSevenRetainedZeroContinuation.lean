import P196.Direct196Overflow.AZeroSevenRetainedContinuation
import P196.Direct196Overflow.AZeroLowMiddleDelay

/-!
A third original column excludes the I9 alternative after SevenRetained/G0/G0.
The same middle tuples remain explicit; the surviving I4 successor is retained.
The third output is unrestricted, and no folded-centre premise is introduced.
-/
namespace Direct196Overflow.AZeroSevenRetainedZeroContinuation
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroHighIResetSevenContinuation
open Direct196Overflow.AZeroSevenRetainedContinuation
open Direct196Overflow.AZeroLowMiddleDelay
set_option autoImplicit false
set_option Elab.async false

def ZeroUpper (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).low ≤ 1 ∧ (s 1).high ≤ 1 ∧
  (s 1).delay.toNat+(s 1).low = 6+(s 1).high ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high = 1 ∧
    (s 6).delay.toNat = 0) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 0 ∧ (s 8).high ≤ 1 ∧
    (s 8).delay.toNat = (s 8).high) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_growth (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

private theorem one_one_linear (q b z : Nat)
    (_a : q ≤ 18) (_b : b ≤ 1) (_hq : (q+b)/10 = 1)
    (_he : (q+1)%10+(q+b)%10 = z) : 2*q+b = z+19 := by
  have qd : (q+1)/10 = 1 := by omega
  have m1 := Nat.mod_add_div (q+1) 10
  have m2 := Nat.mod_add_div (q+b) 10
  rw [qd] at m1
  rw [_hq] at m2
  omega

private theorem zero_zero_linear (q b z : Nat)
    (_hq : (q+b)/10 = 0) (he : q%10+(q+b)%10 = z) :
    2*q+b = z := by
  have hq : q < 10 := by omega
  have hqb : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt hqb] at he
  omega

private theorem zero_upper_inputs
    (l k j i bl bk bj bi : Nat)
    (al : l ≤ 18) (aj : j ≤ 18)
    (blb : bl ≤ 1) (_bkb : bk ≤ 1) (bjb : bj ≤ 1) (_bib : bi ≤ 1)
    (ql : (l+bl)/10 = 1) (qk : (k+bk)/10 = 0)
    (qj : (j+bj)/10 = 1) (_qi : (i+bi)/10 = 0)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = 9) :
    (l = 12 ∧ k = 5 ∧ j = 11 ∧ i = 4 ∧
      bl = 0 ∧ bk = 1 ∧ bj = 1 ∧ bi = 0) ∨
    (l = 13 ∧ k = 7 ∧ j = 14 ∧ i = 9 ∧
      bl = 0 ∧ bk = 0 ∧ bj = 0 ∧ bi = 0) := by
  have ic : (i = 4 ∧ bi = 0) ∨ (i = 9 ∧ bi = 0) := by
    by_cases i9 : i = 9
    · exact Or.inr ⟨i9,by omega⟩
    · have im0 : i+1 < 10 := by omega
      have im1 : i+bi < 10 := by omega
      rw [Nat.mod_eq_of_lt im0,Nat.mod_eq_of_lt im1] at ei
      exact Or.inl ⟨by omega,by omega⟩
  have jl := one_one_linear j bj i aj bjb qj ej
  have kl := zero_zero_linear k bk j qk ek
  have ll := one_one_linear l bl k al blb ql el
  clear el ek ej ei ql qk qj _qi
  rcases ic with ⟨i4,bi0⟩ | ⟨i9,bi0⟩
  · exact Or.inl ⟨by omega,by omega,by omega,i4,
      by omega,by omega,by omega,bi0⟩
  · exact Or.inr ⟨by omega,by omega,by omega,i9,
      by omega,by omega,by omega,bi0⟩

private theorem zero_with_following_column
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (hp : ZeroRetained s) (hinputs : ZeroTailInputs a) (hg0 : a 7 = 0) :
    a 1 = 6+9*(s 1).high ∧ a 2 = 12 ∧ a 3 = 5 ∧ a 4 = 11 ∧
    a 5 = 4 ∧ a 6 = 9 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    a 10 = 0 ∧ ZeroUpper t := by
  have tail : a 6 = 9 ∧ a 8 = 0 ∧ a 9 = 0 ∧ a 10 = 0 := by
    rcases hinputs with ⟨h9,_g0,f0,e0,d0⟩ | ⟨_h,g2,_f,_e,_d⟩ |
      ⟨_h,g7,_f,_e,_d⟩
    · exact ⟨h9,f0,e0,d0⟩
    · omega
    · omega
  obtain ⟨vh,vf,ve,vd⟩ := tail
  rcases hp with ⟨pg,pl,ph,pb,l,k,j,i,h,g,f,e⟩
  have el : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 2 (by decide) (by decide)
  have ek : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he 3 (by decide) (by decide)
  have ej : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
  have ei : (a 5+1)%10+(a 5+(t 5).high)%10 = 9 := by
    simpa only [emit,i.1,if_true,i.2.1,vh] using he 5 (by decide) (by decide)
  have arms := zero_upper_inputs (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high (t 5).high
    (ht 2 (by decide) (by decide)).1
    (ht 4 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1
    ((ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2)
    ((ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2)
    ((ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2)
    ((ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2)
    el ek ej ei
  have range : 6 ≤ a 2 ∧ a 2 ≤ 15 := by
    rcases arms with ⟨v,_,_,_,_,_,_,_⟩ | ⟨v,_,_,_,_,_,_,_⟩ <;> omega
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false]
      using he 1 (by decide) (by decide)
  have pn := bounded_output_balance
    (a 1) (t 1).high (s 1).low (s 1).high (s 1).delay.toNat 6 (a 2)
    (ht 1 (by decide) (by decide)).1
    (ht 1 (by decide) (by decide)).2.2.1 pl
    (ht 1 (by decide) (by decide)).2.2.2.1 pb ep range.1 range.2
  have pm := Nat.mod_add_div (a 1+(s 1).low) 10
  rw [pn.1] at pm
  have pv : a 1+6 = a 2+9*(s 1).high := by omega
  have pgl : (t 1).overflow = 1 :=
    (next_growth (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))).trans pg
  have pll : (t 1).low ≤ 1 := by
    rw [next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)),pn.1]
    exact ph
  have phl := (ht 1 (by decide) (by decide)).2.2.1
  have pnext : (t 1).delay.toNat+(t 1).low+6 = a 2+(t 1).high := by
    rw [next_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) pg,
      next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))]
    exact pn.2
  have nl : ∀ r, 1 ≤ r → r < 10 →
      (t r).low = (a r+(s r).low)/10 :=
    fun r hr hl => next_low (s r) (t r) (a r) (ht r hr hl)
  have no : ∀ r, 1 ≤ r → r < 10 → (t r).overflow = (s r).overflow :=
    fun r hr hl => next_growth (s r) (t r) (a r) (ht r hr hl)
  rcases arms with ⟨vl,vk,vj,vi,bl,bk,bj,bi⟩ | ⟨vl,vk,vj,vi,bl,bk,bj,bi⟩

  · have pval : a 1 = 6+9*(s 1).high := by omega
    have pbal : (t 1).delay.toNat+(t 1).low = 6+(t 1).high := by omega
    have hb6 := (ht 6 (by decide) (by decide)).2.2.1
    have hq6 := (ht 6 (by decide) (by decide)).2.2.2.1.trans h.2.2.1
    rw [vh] at hq6
    have bh : (t 6).high = 1 := by omega
    have hnlow : (t 6).low = 1 := by
      simpa only [vh,h.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 6 (by decide) (by decide)
    have hndelay : (t 6).delay.toNat = 0 := by
      simpa only [vh,bh,Nat.reduceAdd,(show (10 : Nat) % 10 = 0 by decide)]
        using next_delay (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide)) h.1
    have gb := (ht 7 (by decide) (by decide)).2.2.1
    have gblt : (t 7).high < 10 := Nat.lt_of_le_of_lt gb (by decide)
    have bg : (t 7).high = 0 := by
      simpa only [emit,g.1,if_true,g.2.1,hg0,vf,Nat.zero_add,Nat.zero_mod,
        Nat.mod_eq_of_lt gblt] using he 7 (by decide) (by decide)
    have eb := (ht 9 (by decide) (by decide)).2.2.1
    have eblt : (t 9).high < 10 := Nat.lt_of_le_of_lt eb (by decide)
    have be : (t 9).high = 0 := by
      simpa only [emit,e.1,if_true,e.2.1,ve,vd,Nat.zero_add,Nat.zero_mod,
        Nat.mod_eq_of_lt eblt] using he 9 (by decide) (by decide)
    have fb := (ht 8 (by decide) (by decide)).2.2.1
    have fblt : (t 8).high < 10 := Nat.lt_of_le_of_lt fb (by decide)
    have fndelay : (t 8).delay.toNat = (t 8).high := by
      simpa only [vf,Nat.zero_add,Nat.mod_eq_of_lt fblt]
        using next_delay (s 8) (t 8) (a 8) (ht 8 (by decide) (by decide)) f.1
    refine ⟨pval,vl,vk,vj,vi,vh,hg0,vf,ve,vd,?_⟩
    refine ⟨pgl,pll,phl,pbal,
      ⟨(no 2 (by decide) (by decide)).trans l.1,?_,bl⟩,
      ⟨(no 3 (by decide) (by decide)).trans k.1,?_,bk⟩,
      ⟨(no 4 (by decide) (by decide)).trans j.1,?_,bj⟩,
      ⟨(no 5 (by decide) (by decide)).trans i.1,?_,bi⟩,
      ⟨(no 6 (by decide) (by decide)).trans h.1,hnlow,bh,hndelay⟩,
      ⟨(no 7 (by decide) (by decide)).trans g.1,?_,bg⟩,
      ⟨(no 8 (by decide) (by decide)).trans f.1,?_,fb,fndelay⟩,
      ⟨(no 9 (by decide) (by decide)).trans e.1,?_,be⟩⟩
    · simpa only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 2 (by decide) (by decide)
    · simpa only [vk,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 3 (by decide) (by decide)
    · simpa only [vj,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 4 (by decide) (by decide)
    · simpa only [vi,i.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 5 (by decide) (by decide)
    · simpa only [hg0,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 7 (by decide) (by decide)
    · simpa only [vf,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 8 (by decide) (by decide)
    · simpa only [ve,e.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 9 (by decide) (by decide)

  · have pbal : (t 1).delay.toNat+(t 1).low = 7+(t 1).high := by omega
    have ll : (t 2).low = 1 := by
      simpa only [vl,l.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 2 (by decide) (by decide)
    have kl : (t 3).low = 0 := by
      simpa only [vk,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 3 (by decide) (by decide)
    have bound := growing_delay_at_most_one
      (t 1) (t 2) (t 3) (t 4) (u 1) (u 2) (u 3) (u 4)
      (b 1) (b 2) (b 3) (b 4)
      (htn 1 (by decide) (by decide)) (htn 2 (by decide) (by decide))
      (htn 3 (by decide) (by decide)) (htn 4 (by decide) (by decide))
      (hen 1 (by decide) (by decide)) (hen 2 (by decide) (by decide))
      (hen 3 (by decide) (by decide))
      pgl ((no 2 (by decide) (by decide)).trans l.1) ll bl
      ((no 3 (by decide) (by decide)).trans k.1) kl bk bj
    omega

/-- A third original column rules out the I9 branch of the second G0 column. -/
theorem seven_retained_zero_three_columns :
    ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_htm : ∀ r, 1 ≤ r → r < 10 → Transition (u r) (c r) (v r))
    (_hem : ∀ r, 1 ≤ r → r < 10 →
      emit (u r) (c r) (v r).high = c (r+1))
    (_hp : SevenRetained s)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11) (_hg0 : b 7 = 0),
    b 1 = 6+9*(t 1).high ∧ b 2 = 12 ∧ b 3 = 5 ∧ b 4 = 11 ∧
    b 5 = 4 ∧ b 6 = 9 ∧ b 7 = 0 ∧ b 8 = 0 ∧ b 9 = 0 ∧
    b 10 = 0 ∧ ZeroUpper u := by
  intro s t u v a b c ht he htn hen htm hem hp hb hbn hg0
  obtain ⟨_p,_l,_k,_j,_i,_h,_g,_f,_e,_d,ports,inputs⟩ :=
    seven_retained_two_columns s t u a b ht he htn hen hp hb hbn
  exact zero_with_following_column t u v b c htn hen htm hem ports inputs hg0

/-- The physical version retains the same eleven rows and all ten complete maps. -/
theorem physical_seven_retained_zero_three_columns :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hp : SevenRetained (fun r => actualState (W r) (q r) j))
    (_hb : ∀ k, k < 2 → q 10 (j+k) = 0 ∨ q 10 (j+k) = 11)
    (_hg0 : q 7 (j+1) = 0),
    q 1 (j+1) = 6+9*(actualState (W 1) (q 1) (j+1)).high ∧
    q 2 (j+1) = 12 ∧ q 3 (j+1) = 5 ∧ q 4 (j+1) = 11 ∧
    q 5 (j+1) = 4 ∧ q 6 (j+1) = 9 ∧ q 7 (j+1) = 0 ∧
    q 8 (j+1) = 0 ∧ q 9 (j+1) = 0 ∧ q 10 (j+1) = 0 ∧
    ZeroUpper (fun r => actualState (W r) (q r) (j+2)) := by
  intro W q j ha hcols hfit hp hb hg0
  have fits : ∀ k, k < 3 → ∀ r, 1 ≤ r → r < 11 → j+k < W r := by
    intro k hk r hr hrl
    have hx := hfit r hr hrl
    omega
  have th : ∀ k, k < 3 → ∀ r, 1 ≤ r → r < 10 →
      Transition (actualState (W r) (q r) (j+k)) (q r (j+k))
        (actualState (W r) (q r) (j+(k+1))) := by
    intro k hk r hr hrl
    simpa only [Nat.add_assoc] using
      actual_transition_full (W r) (q r) (ha r (by omega)) (j+k)
        (fits k hk r hr (by omega))
  have eh : ∀ k, k < 3 → ∀ r, 1 ≤ r → r < 10 →
      emit (actualState (W r) (q r) (j+k)) (q r (j+k))
        (actualState (W r) (q r) (j+(k+1))).high = q (r+1) (j+k) := by
    intro k hk r hr hrl
    have hx := (actual_emit_full (W r) (q r) (ha r (by omega)) (j+k)
      (fits k hk r hr (by omega))).trans
        (hcols r hrl (j+k) (fits k hk (r+1) (by omega) (by omega))).symm
    simpa only [Nat.add_assoc] using hx
  simpa only [Nat.add_zero,Nat.reduceAdd] using
    seven_retained_zero_three_columns
      (fun r => actualState (W r) (q r) (j+0))
      (fun r => actualState (W r) (q r) (j+1))
      (fun r => actualState (W r) (q r) (j+2))
      (fun r => actualState (W r) (q r) (j+3))
      (fun r => q r (j+0)) (fun r => q r (j+1)) (fun r => q r (j+2))
      (th 0 (by decide)) (eh 0 (by decide))
      (th 1 (by decide)) (eh 1 (by decide))
      (th 2 (by decide)) (eh 2 (by decide))
      hp (hb 0 (by decide)) (hb 1 (by decide)) hg0

#print axioms seven_retained_zero_three_columns
#print axioms physical_seven_retained_zero_three_columns
end Direct196Overflow.AZeroSevenRetainedZeroContinuation
