import P196.Direct196Overflow.AZeroLowGControlContinuation

/-!
A separate two-column obstruction for the high-H branch of the exact
ThirdPorts continuation. All columns use the same original next states.
The low-H branch and the six initial LowG states remain outside this claim.
-/
namespace Direct196Overflow.AZeroLowGThirdHigh
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGControlContinuation
set_option autoImplicit false
set_option Elab.async false

private def HighAfter (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).delay.toNat ≤ 4 ∧
  Port (s 2) 0 0 1 0 ∧ Port (s 3) 0 1 1 0 ∧
  Port (s 4) 0 1 0 0 ∧ Port (s 5) 0 1 1 0 ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧
    (s 6).delay.toNat = 3+(s 6).high) ∧
  Port (s 7) 0 0 1 0 ∧ Port (s 8) 1 1 1 0 ∧
  Port (s 9) 0 0 0 0

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_overflow (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

private theorem next_nongrowth_port
    (s t : State) (q l h : Nat) (ht : Transition s q t)
    (hg : s.overflow = 0) (hl : (q+s.low)/10 = l) (hh : t.high = h) :
    Port t 0 l h 0 := by
  have hd : t.delay.toNat = 0 := by
    have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
    simpa [nextState,hg] using hx
  exact ⟨(next_overflow s t q ht).trans hg,
    (next_low s t q ht).trans hl,hh,hd⟩

private theorem next_growing_port
    (s t : State) (q l h d : Nat) (ht : Transition s q t)
    (hg : s.overflow = 1) (hl : (q+s.low)/10 = l)
    (hh : t.high = h) (hd : (q+t.high)%10 = d) :
    Port t 1 l h d :=
  ⟨(next_overflow s t q ht).trans hg,
    (next_low s t q ht).trans hl,hh,(next_delay s t q ht hg).trans hd⟩

private theorem emit_n (s t : State) (q z l : Nat)
    (he : emit s q t.high = z) (hg : s.overflow = 0) (hl : s.low = l) :
    (q+l)%10+(q+t.high)%10 = z := by
  simpa only [emit,hg,if_true,hl] using he

private theorem emit_o (s t : State) (q z l d : Nat)
    (he : emit s q t.high = z) (hg : s.overflow = 1)
    (hl : s.low = l) (hd : s.delay.toNat = d) :
    (q+l)%10+d = z := by
  simpa only [emit,hg,Nat.one_ne_zero,if_false,hl,hd] using he

private theorem tail_cases
    (g f e d bg bf be : Nat)
    (_hg : g ≤ 18) (_hf : f ≤ 18) (_he : e ≤ 18)
    (_hbg : bg ≤ 1) (_hbf : bf ≤ 1) (_hbe : be ≤ 1)
    (_qg : (g+bg)/10 = 1) (_qf : (f+bf)/10 = 1) (_qe : (e+be)/10 = 0)
    (_eg : g%10+(g+bg)%10 = f)
    (_ef : (f+1)%10 = e) (_ee : e%10+(e+be)%10 = d)
    (hd : d = 0 ∨ d = 11) : g = 9 ∨ g = 14 ∨ g = 17 := by
  rcases hd with hd | hd <;> omega

private theorem zero_one_large
    (q b z : Nat) (_hc : q ≤ 18) (_hb : b ≤ 1)
    (_hz : 10 ≤ z) (_hq : (q+b)/10 = 1)
    (_he : q%10+(q+b)%10 = z) : 2*q+b = z+20 := by
  have hq10 : 10 ≤ q := by omega
  have hdiv : q/10 = 1 := by omega
  have hm0 := Nat.mod_add_div q 10
  have hm1 := Nat.mod_add_div (q+b) 10
  rw [hdiv] at hm0
  rw [_hq] at hm1
  omega

private theorem one_one_image
    (q b z : Nat) (_hc : q ≤ 18) (_hb : b ≤ 1)
    (_hq : (q+b)/10 = 1)
    (_he : (q+1)%10+(q+b)%10 = z) : 2*q+b = z+19 := by
  have hdiv : (q+1)/10 = 1 := by omega
  have hm0 := Nat.mod_add_div (q+1) 10
  have hm1 := Nat.mod_add_div (q+b) 10
  rw [hdiv] at hm0
  rw [_hq] at hm1
  omega

private theorem one_zero_large
    (q b z : Nat) (_hb : b ≤ 1) (_hz : 10 ≤ z)
    (_hq : (q+b)/10 = 0)
    (_he : (q+1)%10+(q+b)%10 = z) : 2*q+b+1 = z := by
  have hq8 : q ≤ 8 := by omega
  have hm0 : (q+1)%10 = q+1 := Nat.mod_eq_of_lt (by omega)
  have hm1 : (q+b)%10 = q+b := Nat.mod_eq_of_lt (by omega)
  rw [hm0,hm1] at _he
  omega

private theorem high_six
    (h bh i bi g : Nat)
    (_hc : h ≤ 18) (_ic : i ≤ 18) (_hb : bh ≤ 1) (_ib : bi ≤ 1)
    (_qh : (h+bh)/10 = 1) (_qi : (i+bi)/10 = 1)
    (_eh : h%10+6 = g) (_ei : i%10+(i+bi)%10 = h)
    (hg : g = 9 ∨ g = 14 ∨ g = 17) : h = 13 ∧ g = 9 := by
  rcases hg with h9 | h14 | h17 <;> omega

private theorem one_three
    (q b eta : Nat) (_hc : q ≤ 18) (_hb : b ≤ 1)
    (_hq : (q+b)/10 = eta)
    (_he : (q+1)%10+(3+eta) = 9) : q = 5 ∨ q = 14 := by
  have heta : eta = 0 ∨ eta = 1 := by omega
  rcases heta with h0 | h1
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private def FirstNumbers (a b : Nat → Nat) (p : Nat) : Prop :=
  ((a 1 = 3 ∧ p = 0) ∨ (a 1 = 12 ∧ p = 1)) ∧
  a 2 = 8 ∧ a 3 = 18 ∧ a 4 = 18 ∧ a 5 = 16 ∧
  a 6 = 13 ∧ a 7 = 9 ∧ a 8 = 9 ∧ a 9 = 0 ∧
  b 2 = 1 ∧ b 3 = 1 ∧ b 4 = 0 ∧ b 5 = 1 ∧
  b 7 = 1 ∧ b 8 = 1 ∧ b 9 = 0


private theorem two_bit_even_fixed (q b n : Nat)
    (_hb : b ≤ 1) (_eq : 2*q+b = 2*n) : q = n ∧ b = 0 := by
  omega

private theorem two_bit_odd_fixed (q b n : Nat)
    (_hb : b ≤ 1) (_eq : 2*q+b = 2*n+1) : q = n ∧ b = 1 := by
  omega

private theorem one_after_eighteen (q b : Nat)
    (_hb : b ≤ 1) (_eq : 2*q+b+1 = 18) : q = 8 ∧ b = 1 := by
  omega

private theorem first_head_input (q b p : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (_hp : p ≤ 1)
    (_quot : (q+b)/10 = p) (hem : q%10+(5+p) = 8) :
    (q = 3 ∧ p = 0) ∨ (q = 12 ∧ p = 1) := by
  have hpbit : p = 0 ∨ p = 1 := by omega
  rcases hpbit with p0 | p1
  · have qlt : q < 10 := by omega
    rw [Nat.mod_eq_of_lt qlt] at hem
    exact Or.inl ⟨by omega,p0⟩
  · have qn9 : q ≠ 9 := by
      intro q9
      simp only [q9,Nat.reduceMod] at hem
      omega
    have qdiv : q/10 = 1 := by omega
    have qm := Nat.mod_add_div q 10
    rw [qdiv] at qm
    exact Or.inr ⟨by omega,p1⟩

private theorem nine_high_bit (b : Nat)
    (_hb : b ≤ 1) (_quot : (9+b)/10 = 1) : b = 1 := by
  omega

private theorem binary_zero_inlet (b d : Nat)
    (_hb : b ≤ 1) (_eq : b = d) (hd : d = 0 ∨ d = 11) : b = 0 := by
  rcases hd with d0 | d11 <;> omega

private theorem first_numbers (a b : Nat → Nat) (p : Nat)
    (cap : ∀ r, 1 ≤ r → r < 10 → a r ≤ 18)
    (bit : ∀ r, 1 ≤ r → r < 10 → b r ≤ 1)
    (_hp : p ≤ 1)
    (_q1 : (a 1+b 1)/10 = p)
    (_q2 : (a 2+b 2)/10 = 0)
    (_q3 : (a 3+b 3)/10 = 1)
    (_q4 : (a 4+b 4)/10 = 1)
    (_q5 : (a 5+b 5)/10 = 1)
    (_q6 : (a 6+b 6)/10 = 1)
    (_q7 : (a 7+b 7)/10 = 1)
    (_q8 : (a 8+b 8)/10 = 1)
    (_q9 : (a 9+b 9)/10 = 0)
    (_e1 : (a 1+0)%10+(5+p) = a 2)
    (_e2 : (a 2+1)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+0)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+0)%10+(a 5+b 5)%10 = a 6)
    (_e6 : (a 6+0)%10+(6) = a 7)
    (_e7 : (a 7+0)%10+(a 7+b 7)%10 = a 8)
    (_e8 : (a 8+1)%10+(0) = a 9)
    (_e9 : (a 9+0)%10+(a 9+b 9)%10 = a 10)
    (hd : a 10 = 0 ∨ a 10 = 11) : FirstNumbers a b p := by
  have ac1 := cap 1 (by decide) (by decide)
  have bc1 := bit 1 (by decide) (by decide)
  have bc2 := bit 2 (by decide) (by decide)
  have ac3 := cap 3 (by decide) (by decide)
  have bc3 := bit 3 (by decide) (by decide)
  have ac4 := cap 4 (by decide) (by decide)
  have bc4 := bit 4 (by decide) (by decide)
  have ac5 := cap 5 (by decide) (by decide)
  have bc5 := bit 5 (by decide) (by decide)
  have ac6 := cap 6 (by decide) (by decide)
  have bc6 := bit 6 (by decide) (by decide)
  have ac7 := cap 7 (by decide) (by decide)
  have bc7 := bit 7 (by decide) (by decide)
  have ac8 := cap 8 (by decide) (by decide)
  have bc8 := bit 8 (by decide) (by decide)
  have ac9 := cap 9 (by decide) (by decide)
  have bc9 := bit 9 (by decide) (by decide)
  have hG := tail_cases (a 7) (a 8) (a 9) (a 10) (b 7) (b 8) (b 9)
    ac7 ac8 ac9 bc7 bc8 bc9 _q7 _q8 _q9 _e7 _e8 _e9 hd
  obtain ⟨v6,v7⟩ := high_six (a 6) (b 6) (a 5) (b 5) (a 7)
    ac6 ac5 bc6 bc5 _q6 _q5 _e6 _e5 hG
  have ri := zero_one_large (a 5) (b 5) (a 6)
    ac5 bc5 (by rw [v6]; decide) _q5 _e5
  obtain ⟨v5,bi⟩ := two_bit_odd_fixed (a 5) (b 5) 16 bc5
    (by simpa only [v6,Nat.reduceAdd,Nat.reduceMul] using ri)
  have rj := zero_one_large (a 4) (b 4) (a 5)
    ac4 bc4 (by rw [v5]; decide) _q4 _e4
  obtain ⟨v4,bj⟩ := two_bit_even_fixed (a 4) (b 4) 18 bc4
    (by simpa only [v5,Nat.reduceAdd,Nat.reduceMul] using rj)
  have rk := one_one_image (a 3) (b 3) (a 4)
    ac3 bc3 _q3 _e3
  obtain ⟨v3,bk⟩ := two_bit_odd_fixed (a 3) (b 3) 18 bc3
    (by simpa only [v4,Nat.reduceAdd,Nat.reduceMul] using rk)
  have rl := one_zero_large (a 2) (b 2) (a 3)
    bc2 (by rw [v3]; decide) _q2 _e2
  obtain ⟨v2,bl⟩ := one_after_eighteen (a 2) (b 2) bc2
    (by simpa only [v3] using rl)

  have hp := first_head_input (a 1) (b 1) p ac1 bc1 _hp _q1
    (by simpa only [Nat.add_zero,v2] using _e1)
  have bg := nine_high_bit (b 7) bc7
    (by simpa only [v7] using _q7)
  have v8 : a 8 = 9 := by
    simpa only [v7,bg,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using _e7.symm
  have bf := nine_high_bit (b 8) bc8
    (by simpa only [v8] using _q8)
  have v9 : a 9 = 0 := by
    simpa only [v8,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using _e8.symm
  have b9lt : b 9 < 10 := Nat.lt_of_le_of_lt bc9 (by decide)
  have be := binary_zero_inlet (b 9) (a 10) bc9
    (by simpa only [v9,Nat.add_zero,Nat.zero_add,Nat.zero_mod,
      Nat.mod_eq_of_lt b9lt] using _e9) hd
  exact ⟨hp,v2,v3,v4,v5,v6,v7,v8,v9,bl,bk,bj,bi,bg,bf,be⟩

private theorem first_after (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ThirdPorts s) (hH : (s 6).high = 1)
    (hb : a 10 = 0 ∨ a 10 = 11) : HighAfter t := by
  rcases hp with ⟨_rb,pb,_hb,_r,p,l,k,j,i,h,g,f,e⟩
  have cap : ∀ r, 1 ≤ r → r < 10 → a r ≤ 18 :=
    fun r hlo hr => (ht r hlo hr).1
  have bit : ∀ r, 1 ≤ r → r < 10 → (t r).high ≤ 1 :=
    fun r hlo hr => (ht r hlo hr).2.2.1
  have q1 : (a 1+(t 1).high)/10 = (s 1).high :=
    (ht 1 (by decide) (by decide)).2.2.2.1.trans p.2.2.1
  have em1 : (a 1+0)%10+(5+(s 1).high) = a 2 :=
    emit_o (s 1) (t 1) (a 1) (a 2) 0 (5+(s 1).high)
      (he 1 (by decide) (by decide)) p.1 p.2.1 p.2.2.2
  have q2 : (a 2+(t 2).high)/10 = 0 :=
    (ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2.1
  have em2 : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 :=
    emit_n (s 2) (t 2) (a 2) (a 3) 1
      (he 2 (by decide) (by decide)) l.1 l.2.1
  have q3 : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have em3 : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 :=
    emit_n (s 3) (t 3) (a 3) (a 4) 1
      (he 3 (by decide) (by decide)) k.1 k.2.1
  have q4 : (a 4+(t 4).high)/10 = 1 :=
    (ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2.1
  have em4 : (a 4+0)%10+(a 4+(t 4).high)%10 = a 5 :=
    emit_n (s 4) (t 4) (a 4) (a 5) 0
      (he 4 (by decide) (by decide)) j.1 j.2.1
  have q5 : (a 5+(t 5).high)/10 = 1 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2.1
  have em5 : (a 5+0)%10+(a 5+(t 5).high)%10 = a 6 :=
    emit_n (s 5) (t 5) (a 5) (a 6) 0
      (he 5 (by decide) (by decide)) i.1 i.2.1
  have q6 : (a 6+(t 6).high)/10 = 1 :=
    (ht 6 (by decide) (by decide)).2.2.2.1.trans hH
  have em6 : (a 6+0)%10+(6) = a 7 :=
    emit_o (s 6) (t 6) (a 6) (a 7) 0 (6)
      (he 6 (by decide) (by decide)) h.1 h.2.1 (by simpa only [hH,Nat.reduceAdd] using h.2.2.2)
  have q7 : (a 7+(t 7).high)/10 = 1 :=
    (ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2.1
  have em7 : (a 7+0)%10+(a 7+(t 7).high)%10 = a 8 :=
    emit_n (s 7) (t 7) (a 7) (a 8) 0
      (he 7 (by decide) (by decide)) g.1 g.2.1
  have q8 : (a 8+(t 8).high)/10 = 1 :=
    (ht 8 (by decide) (by decide)).2.2.2.1.trans f.2.2.1
  have em8 : (a 8+1)%10+(0) = a 9 :=
    emit_o (s 8) (t 8) (a 8) (a 9) 1 (0)
      (he 8 (by decide) (by decide)) f.1 f.2.1 f.2.2.2
  have q9 : (a 9+(t 9).high)/10 = 0 :=
    (ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2.1
  have em9 : (a 9+0)%10+(a 9+(t 9).high)%10 = a 10 :=
    emit_n (s 9) (t 9) (a 9) (a 10) 0
      (he 9 (by decide) (by decide)) e.1 e.2.1
  have hn := first_numbers a (fun r => (t r).high) (s 1).high cap bit pb
    q1 q2 q3 q4 q5 q6 q7 q8 q9 em1 em2 em3 em4 em5 em6 em7 em8 em9 hb
  rcases hn with ⟨pnum,v2,v3,v4,v5,v6,v7,v8,v9,b2,b3,b4,b5,b7,b8,b9⟩
  have np := (next_overflow (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans p.1
  have ndp := next_delay (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide)) p.1
  have bp := bit 1 (by decide) (by decide)
  have pd : (t 1).delay.toNat ≤ 4 := by
    rcases pnum with ⟨v1,_p0⟩ | ⟨v1,_p1⟩ <;> omega
  have n2 : Port (t 2) 0 0 1 0 :=
    next_nongrowth_port (s 2) (t 2) (a 2) 0 1
      (ht 2 (by decide) (by decide)) l.1
      (by simp only [v2,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) b2
  have n3 : Port (t 3) 0 1 1 0 :=
    next_nongrowth_port (s 3) (t 3) (a 3) 1 1
      (ht 3 (by decide) (by decide)) k.1
      (by simp only [v3,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) b3
  have n4 : Port (t 4) 0 1 0 0 :=
    next_nongrowth_port (s 4) (t 4) (a 4) 1 0
      (ht 4 (by decide) (by decide)) j.1
      (by simp only [v4,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) b4
  have n5 : Port (t 5) 0 1 1 0 :=
    next_nongrowth_port (s 5) (t 5) (a 5) 1 1
      (ht 5 (by decide) (by decide)) i.1
      (by simp only [v5,i.2.1,Nat.reduceAdd,Nat.reduceDiv]) b5
  have n7 : Port (t 7) 0 0 1 0 :=
    next_nongrowth_port (s 7) (t 7) (a 7) 0 1
      (ht 7 (by decide) (by decide)) g.1
      (by simp only [v7,g.2.1,Nat.reduceAdd,Nat.reduceDiv]) b7
  have n9 : Port (t 9) 0 0 0 0 :=
    next_nongrowth_port (s 9) (t 9) (a 9) 0 0
      (ht 9 (by decide) (by decide)) e.1
      (by simp only [v9,e.2.1,Nat.reduceAdd,Nat.reduceDiv]) b9
  have nh := (next_overflow (s 6) (t 6) (a 6)
    (ht 6 (by decide) (by decide))).trans h.1
  have hl : (t 6).low = 1 := by
    simpa only [v6,h.2.1,Nat.reduceAdd,Nat.reduceDiv] using
      next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
  have ndh := next_delay (s 6) (t 6) (a 6)
    (ht 6 (by decide) (by decide)) h.1
  have bh := bit 6 (by decide) (by decide)
  have hdelay : (t 6).delay.toNat = 3+(t 6).high := by omega
  have n8 : Port (t 8) 1 1 1 0 :=
    next_growing_port (s 8) (t 8) (a 8) 1 1 0
      (ht 8 (by decide) (by decide)) f.1
      (by simp only [v8,f.2.1,Nat.reduceAdd,Nat.reduceDiv]) b8
      (by simp only [v8,b8,Nat.reduceAdd,Nat.reduceMod])
  exact ⟨np,pd,n2,n3,n4,n5,⟨nh,hl,hdelay⟩,n7,n8,n9⟩

private theorem second_numbers (a b : Nat → Nat) (eta : Nat)
    (cap : ∀ r, 1 ≤ r → r < 10 → a r ≤ 18)
    (bit : ∀ r, 1 ≤ r → r < 10 → b r ≤ 1)
    (_q2 : (a 2+b 2)/10 = 1)
    (_q3 : (a 3+b 3)/10 = 1)
    (_q4 : (a 4+b 4)/10 = 0)
    (_q5 : (a 5+b 5)/10 = 1)
    (_q6 : (a 6+b 6)/10 = eta)
    (_q7 : (a 7+b 7)/10 = 1)
    (_q8 : (a 8+b 8)/10 = 1)
    (_q9 : (a 9+b 9)/10 = 0)
    (_e2 : (a 2+0)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+1)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+1)%10+(a 5+b 5)%10 = a 6)
    (_e6 : (a 6+1)%10+(3+eta) = a 7)
    (_e7 : (a 7+0)%10+(a 7+b 7)%10 = a 8)
    (_e8 : (a 8+1)%10+(0) = a 9)
    (_e9 : (a 9+0)%10+(a 9+b 9)%10 = a 10)
    (hd : a 10 = 0 ∨ a 10 = 11) : a 2 = 16 := by
  have ac2 := cap 2 (by decide) (by decide)
  have bc2 := bit 2 (by decide) (by decide)
  have ac3 := cap 3 (by decide) (by decide)
  have bc3 := bit 3 (by decide) (by decide)
  have ac4 := cap 4 (by decide) (by decide)
  have bc4 := bit 4 (by decide) (by decide)
  have ac5 := cap 5 (by decide) (by decide)
  have bc5 := bit 5 (by decide) (by decide)
  have ac6 := cap 6 (by decide) (by decide)
  have bc6 := bit 6 (by decide) (by decide)
  have ac7 := cap 7 (by decide) (by decide)
  have bc7 := bit 7 (by decide) (by decide)
  have ac8 := cap 8 (by decide) (by decide)
  have bc8 := bit 8 (by decide) (by decide)
  have ac9 := cap 9 (by decide) (by decide)
  have bc9 := bit 9 (by decide) (by decide)
  have hG := tail_cases (a 7) (a 8) (a 9) (a 10) (b 7) (b 8) (b 9)
    ac7 ac8 ac9 bc7 bc8 bc9 _q7 _q8 _q9 _e7 _e8 _e9 hd
  have heta : eta ≤ 1 := by omega
  have hm := Nat.mod_lt (a 6+1) (by decide : 0 < 10)
  have v7 : a 7 = 9 := by
    rcases hG with h9 | h14 | h17 <;> omega
  have hH := one_three (a 6) (b 6) eta ac6 bc6 _q6
    (by simpa only [v7] using _e6)
  have ri := one_one_image (a 5) (b 5) (a 6) ac5 bc5 _q5 _e5
  have hI : a 5 = 12 ∨ a 5 = 16 := by
    rcases hH with h5 | h14
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have rj := one_zero_large (a 4) (b 4) (a 5) bc4 (by omega) _q4 _e4
  have hJ : a 4 = 5 ∨ a 4 = 7 := by
    rcases hI with h12 | h16
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have rk := one_one_image (a 3) (b 3) (a 4) ac3 bc3 _q3 _e3
  have hK : a 3 = 12 ∨ a 3 = 13 := by
    rcases hJ with h5 | h7
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have rl := zero_one_large (a 2) (b 2) (a 3) ac2 bc2 (by omega) _q2 _e2
  rcases hK with h12 | h13 <;> omega

private theorem high_after_impossible (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : HighAfter s) (hb : a 10 = 0 ∨ a 10 = 11) : False := by
  rcases hp with ⟨pg,pd,l,k,j,i,h,g,f,e⟩
  have cap : ∀ r, 1 ≤ r → r < 10 → a r ≤ 18 :=
    fun r hlo hr => (ht r hlo hr).1
  have bit : ∀ r, 1 ≤ r → r < 10 → (t r).high ≤ 1 :=
    fun r hlo hr => (ht r hlo hr).2.2.1
  have q2 : (a 2+(t 2).high)/10 = 1 :=
    (ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2.1
  have em2 : (a 2+0)%10+(a 2+(t 2).high)%10 = a 3 :=
    emit_n (s 2) (t 2) (a 2) (a 3) 0
      (he 2 (by decide) (by decide)) l.1 l.2.1
  have q3 : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have em3 : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 :=
    emit_n (s 3) (t 3) (a 3) (a 4) 1
      (he 3 (by decide) (by decide)) k.1 k.2.1
  have q4 : (a 4+(t 4).high)/10 = 0 :=
    (ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2.1
  have em4 : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 :=
    emit_n (s 4) (t 4) (a 4) (a 5) 1
      (he 4 (by decide) (by decide)) j.1 j.2.1
  have q5 : (a 5+(t 5).high)/10 = 1 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2.1
  have em5 : (a 5+1)%10+(a 5+(t 5).high)%10 = a 6 :=
    emit_n (s 5) (t 5) (a 5) (a 6) 1
      (he 5 (by decide) (by decide)) i.1 i.2.1
  have q6 : (a 6+(t 6).high)/10 = (s 6).high :=
    (ht 6 (by decide) (by decide)).2.2.2.1
  have em6 : (a 6+1)%10+(3+(s 6).high) = a 7 :=
    emit_o (s 6) (t 6) (a 6) (a 7) 1 (3+(s 6).high)
      (he 6 (by decide) (by decide)) h.1 h.2.1 h.2.2
  have q7 : (a 7+(t 7).high)/10 = 1 :=
    (ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2.1
  have em7 : (a 7+0)%10+(a 7+(t 7).high)%10 = a 8 :=
    emit_n (s 7) (t 7) (a 7) (a 8) 0
      (he 7 (by decide) (by decide)) g.1 g.2.1
  have q8 : (a 8+(t 8).high)/10 = 1 :=
    (ht 8 (by decide) (by decide)).2.2.2.1.trans f.2.2.1
  have em8 : (a 8+1)%10+(0) = a 9 :=
    emit_o (s 8) (t 8) (a 8) (a 9) 1 (0)
      (he 8 (by decide) (by decide)) f.1 f.2.1 f.2.2.2
  have q9 : (a 9+(t 9).high)/10 = 0 :=
    (ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2.1
  have em9 : (a 9+0)%10+(a 9+(t 9).high)%10 = a 10 :=
    emit_n (s 9) (t 9) (a 9) (a 10) 0
      (he 9 (by decide) (by decide)) e.1 e.2.1
  have hL := second_numbers a (fun r => (t r).high) (s 6).high cap bit
    q2 q3 q4 q5 q6 q7 q8 q9 em2 em3 em4 em5 em6 em7 em8 em9 hb
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using
      he 1 (by decide) (by decide)
  have hm := Nat.mod_lt (a 1+(s 1).low) (by decide : 0 < 10)
  omega

/-- Only the high-H branch of the retained ThirdPorts tuple is excluded.
The second column starts from exactly the first column's target states. -/
theorem third_ports_high_H_two_columns_impossible
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (ht' : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (he' : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (hp : ThirdPorts s) (hH : (s 6).high = 1)
    (haBinary : a 10 = 0 ∨ a 10 = 11)
    (hbBinary : b 10 = 0 ∨ b 10 = 11) : False := by
  have hnext := first_after s t a ht he hp hH haBinary
  exact high_after_impossible t u b ht' he' hnext hbBinary

#print axioms third_ports_high_H_two_columns_impossible
end Direct196Overflow.AZeroLowGThirdHigh
