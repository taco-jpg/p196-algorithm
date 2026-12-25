import P196.Direct196Overflow.AZeroLowGUpperSixNext
import P196.Direct196Overflow.AZeroLowMiddleDelay

/-!
The first arm of SixContinuation cannot emit G14 with current H.high0
when its same successor has another original P/L/K/J column.
No binary-output premise is needed once G14 is specified.
The other first-arm choices and the entire second arm remain open.
-/
namespace Direct196Overflow.AZeroLowGUpperSixFirstLow
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGUpperSixNext
set_option autoImplicit false
set_option Elab.async false

private theorem growing_five_input (q b : Nat)
    (_hq : (q+b)/10 = 0) (he : (q+1)%10+8 = 14) : q = 5 := by
  have qlt : q < 10 := by omega
  have qnine : q ≠ 9 := by
    intro h
    simp only [h,Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have qnext : q+1 < 10 := by omega
  rw [Nat.mod_eq_of_lt qnext] at he
  omega

private theorem zero_zero_five (q b : Nat)
    (_hb : b ≤ 1) (_hq : (q+b)/10 = 0)
    (he : q%10+(q+b)%10 = 5) : q = 2 ∧ b = 1 := by
  have qlt : q < 10 := by omega
  have qsum : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt qlt,Nat.mod_eq_of_lt qsum] at he
  omega

private theorem zero_one_two (q b : Nat)
    (_hc : q ≤ 18) (_hb : b ≤ 1) (hq : (q+b)/10 = 1)
    (he : q%10+(q+b)%10 = 2) : q = 11 ∧ b = 0 := by
  have qnine : q ≠ 9 := by
    intro h
    have b1 : b = 1 := by omega
    simp only [h,b1,Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have qdiv : q/10 = 1 := by omega
  have hm0 := Nat.mod_add_div q 10
  have hm1 := Nat.mod_add_div (q+b) 10
  rw [qdiv] at hm0
  rw [hq] at hm1
  omega

private theorem one_zero_eleven (q b : Nat)
    (_hb : b ≤ 1) (_hq : (q+b)/10 = 0)
    (he : (q+1)%10+(q+b)%10 = 11) : q = 5 ∧ b = 0 := by
  have qlt : q < 10 := by omega
  have qsum : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt qsum] at he
  have qnine : q ≠ 9 := by
    intro h
    simp only [h,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at he
    omega
  have qnext : q+1 < 10 := by omega
  rw [Nat.mod_eq_of_lt qnext] at he
  omega

private theorem one_one_five (q b : Nat)
    (_hc : q ≤ 18) (_hb : b ≤ 1) (hq : (q+b)/10 = 1)
    (he : (q+1)%10+(q+b)%10 = 5) : q = 12 ∧ b = 0 := by
  have qdiv : (q+1)/10 = 1 := by omega
  have hm0 := Nat.mod_add_div (q+1) 10
  have hm1 := Nat.mod_add_div (q+b) 10
  rw [qdiv] at hm0
  rw [hq] at hm1
  omega

private theorem head_thirteen (q b p : Nat)
    (_hc : q ≤ 18) (_hb : b ≤ 1) (_hp : p ≤ 1)
    (_qmin : 5 ≤ q) (_quot : (q+b)/10 = p)
    (he : q%10+(8+p) = 12) : q = 13 := by
  have p1 : p = 1 := by
    by_cases p0 : p = 0
    · have qlt : q < 10 := by omega
      rw [Nat.mod_eq_of_lt qlt] at he
      omega
    · omega
  have qnine : q ≠ 9 := by
    intro h
    simp only [h,Nat.reduceMod] at he
    omega
  have qdiv : q/10 = 1 := by omega
  have hm := Nat.mod_add_div q 10
  rw [qdiv] at hm
  omega

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_overflow (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem emit_n (s t : State) (q z l : Nat)
    (he : emit s q t.high = z) (hg : s.overflow = 0) (hl : s.low = l) :
    (q+l)%10+(q+t.high)%10 = z := by
  simpa only [emit,hg,if_true,hl] using he

private theorem emit_o (s t : State) (q z l d : Nat)
    (he : emit s q t.high = z) (hg : s.overflow = 1)
    (hl : s.low = l) (hd : s.delay.toNat = d) :
    (q+l)%10+d = z := by
  simpa only [emit,hg,Nat.one_ne_zero,if_false,hl,hd] using he

private theorem first_low_impossible
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (htn : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (hen : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (rg : (s 0).overflow = 1) (rl : (s 0).low ≤ 1)
    (rb : (s 0).delay.toNat+(s 0).low = 6+(s 0).high)
    (pb : (s 1).high ≤ 1)
    (p : Port (s 1) 1 0 (s 1).high (8+(s 1).high))
    (l : Port (s 2) 0 1 1 0) (k : Port (s 3) 0 1 0 0)
    (j : Port (s 4) 0 0 1 0) (i : Port (s 5) 0 0 0 0)
    (h : Port (s 6) 1 1 (s 6).high (8+(s 6).high))
    (hH : (s 6).high = 0) (hG : a 7 = 14) : False := by
  have eh := emit_o (s 6) (t 6) (a 6) (a 7) 1 (8+(s 6).high)
    (he 6 (by decide)) h.1 h.2.1 h.2.2.2
  have v6 : a 6 = 5 := growing_five_input (a 6) (t 6).high
    ((ht 6 (by decide)).2.2.2.1.trans hH)
    (by simpa only [hH,hG,Nat.reduceAdd] using eh)
  have ei := emit_n (s 5) (t 5) (a 5) (a 6) 0
    (he 5 (by decide)) i.1 i.2.1
  obtain ⟨v5,_bi1⟩ := zero_zero_five (a 5) (t 5).high
    (ht 5 (by decide)).2.2.1
    ((ht 5 (by decide)).2.2.2.1.trans i.2.2.1)
    (by simpa only [Nat.add_zero,v6] using ei)
  have ej := emit_n (s 4) (t 4) (a 4) (a 5) 0
    (he 4 (by decide)) j.1 j.2.1
  obtain ⟨v4,bj0⟩ := zero_one_two (a 4) (t 4).high
    (ht 4 (by decide)).1 (ht 4 (by decide)).2.2.1
    ((ht 4 (by decide)).2.2.2.1.trans j.2.2.1)
    (by simpa only [Nat.add_zero,v5] using ej)
  have ek := emit_n (s 3) (t 3) (a 3) (a 4) 1
    (he 3 (by decide)) k.1 k.2.1
  obtain ⟨v3,bk0⟩ := one_zero_eleven (a 3) (t 3).high
    (ht 3 (by decide)).2.2.1
    ((ht 3 (by decide)).2.2.2.1.trans k.2.2.1)
    (by simpa only [v4] using ek)
  have el := emit_n (s 2) (t 2) (a 2) (a 3) 1
    (he 2 (by decide)) l.1 l.2.1
  obtain ⟨v2,bl0⟩ := one_one_five (a 2) (t 2).high
    (ht 2 (by decide)).1 (ht 2 (by decide)).2.2.1
    ((ht 2 (by decide)).2.2.2.1.trans l.2.2.1)
    (by simpa only [v3] using el)
  have rmin : 5 ≤ (s 0).delay.toNat := by omega
  have er : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,rg,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have pmin : 5 ≤ a 1 := by omega
  have ep := emit_o (s 1) (t 1) (a 1) (a 2) 0 (8+(s 1).high)
    (he 1 (by decide)) p.1 p.2.1 p.2.2.2
  have v1 : a 1 = 13 := head_thirteen (a 1) (t 1).high (s 1).high
    (ht 1 (by decide)).1 (ht 1 (by decide)).2.2.1 pb pmin
    (ht 1 (by decide)).2.2.2.1
    (by simpa only [Nat.add_zero,v2] using ep)
  have dp : (t 1).delay.toNat = (13+(t 1).high)%10 := by
    have hx := congrArg (fun v : State => v.delay.toNat)
      (ht 1 (by decide)).2.2.2.2
    simpa [nextState,p.1,v1] using hx
  have pd3 : 3 ≤ (t 1).delay.toNat := by
    have bp := (ht 1 (by decide)).2.2.1
    omega
  have lp : (t 2).low = 1 := by
    simpa only [v2,l.2.1,Nat.reduceAdd,Nat.reduceDiv] using
      next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
  have kp : (t 3).low = 0 := by
    simpa only [v3,k.2.1,Nat.reduceAdd,Nat.reduceDiv] using
      next_low (s 3) (t 3) (a 3) (ht 3 (by decide))
  have bound := AZeroLowMiddleDelay.growing_delay_at_most_one
    (t 1) (t 2) (t 3) (t 4) (u 1) (u 2) (u 3) (u 4)
    (b 1) (b 2) (b 3) (b 4)
    (htn 1 (by decide)) (htn 2 (by decide))
    (htn 3 (by decide)) (htn 4 (by decide))
    (hen 1 (by decide)) (hen 2 (by decide)) (hen 3 (by decide))
    ((next_overflow _ _ _ (ht 1 (by decide))).trans p.1)
    ((next_overflow _ _ _ (ht 2 (by decide))).trans l.1) lp bl0
    ((next_overflow _ _ _ (ht 3 (by decide))).trans k.1) kp bk0 bj0
  omega

theorem first_arm_low_H_fourteen_impossible
    (v : Nat → Nat) (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (htn : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (hen : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hp : SixContinuation v s) (hv : v 1 = 8)
    (hH : (s 6).high = 0) (hG : a 7 = 14) : False := by
  rcases hp with ⟨_vg,_vh,_vi,_vf,_ve,_vd,rg,rl,_rh,pb,_hb,
    l,i,h,_g,_f,_e,arms⟩
  rcases arms with
    ⟨_v1,_v2,_v3,_v4,rb,p,k,j⟩ |
    ⟨v1,_v2,_v3,_v4,_rb,_p,_k,_j⟩
  · exact first_low_impossible s t u a b ht he htn hen
      rg rl rb pb p l k j i h hH hG
  · omega

#print axioms first_arm_low_H_fourteen_impossible
end Direct196Overflow.AZeroLowGUpperSixFirstLow
