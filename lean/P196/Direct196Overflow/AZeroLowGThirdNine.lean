import P196.Direct196Overflow.AZeroLowGControlContinuation
import P196.Direct196Overflow.AZeroLowCarryPropagation
import P196.Direct196Overflow.AZeroAbsorbingHigh

/-!
Necessary three-column continuation of ThirdPorts with H high0 and
first G input9. The shared second target is either an existing high trap
or the exact surviving profile below. Only the first two outputs are
required to be binary. No full-family exclusion is asserted.
-/
namespace Direct196Overflow.AZeroLowGThirdNine
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroAbsorbingHigh
set_option autoImplicit false
set_option Elab.async false

/-- The unresolved successor retains its upstream P balance and all
P/L/K/J/I/H/G/F/E ports on the same tuple. -/
def NineSurvivor (s : Nat → State) : Prop :=
  (s 1).high ≤ 1 ∧ (s 1).low ≤ 1 ∧ (s 6).high ≤ 1 ∧
  (s 1).overflow = 1 ∧
  (s 1).delay.toNat + (s 1).low = 2 + (s 1).high ∧
  Port (s 2) 0 0 0 0 ∧ Port (s 3) 0 1 1 0 ∧
  Port (s 4) 0 0 1 0 ∧ Port (s 5) 0 0 1 0 ∧
  Port (s 6) 1 1 (s 6).high (4+(s 6).high) ∧
  Port (s 7) 0 0 1 0 ∧ Port (s 8) 1 1 1 0 ∧
  Port (s 9) 0 0 0 0

private def NineFirst (s : Nat → State) : Prop :=
  (s 1).high ≤ 1 ∧ (s 1).low ≤ 1 ∧ (s 6).high ≤ 1 ∧
  (s 1).overflow = 1 ∧
  (s 1).delay.toNat + (s 1).low = 3 + (s 1).high ∧
  Port (s 2) 0 0 0 0 ∧ Port (s 3) 0 1 1 0 ∧
  Port (s 4) 0 1 0 0 ∧ Port (s 5) 0 1 0 0 ∧
  Port (s 6) 1 0 (s 6).high (4+(s 6).high) ∧
  Port (s 7) 0 0 1 0 ∧ Port (s 8) 1 1 1 0 ∧
  Port (s 9) 0 0 0 0

private def SmallAfter (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).delay.toNat ≤ 2 ∧
  Port (s 2) 0 0 1 0 ∧ Port (s 3) 0 1 1 0 ∧
  (s 4).high = 1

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


private theorem zero_zero_linear (q b y : Nat)
    (_hb : b ≤ 1) (hq : (q+b)/10 = 0)
    (he : q%10+(q+b)%10 = y) : y = 2*q+b := by
  have hlt : q+b < 10 := by omega
  have hq0 : q < 10 := by omega
  rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hlt] at he
  omega

private theorem one_one_linear (q b y : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (hdiv : (q+b)/10 = 1)
    (he : (q+1)%10+(q+b)%10 = y) : y+19 = 2*q+b := by
  have hq9 : 9 ≤ q := by omega
  have hdiv1 : (q+1)/10 = 1 := by omega
  have r1 := Nat.mod_add_div (q+1) 10
  have r2 := Nat.mod_add_div (q+b) 10
  rw [hdiv1] at r1
  rw [hdiv] at r2
  omega

private theorem one_zero_cases (q b y : Nat)
    (_hb : b ≤ 1) (hdiv : (q+b)/10 = 0)
    (he : (q+1)%10+(q+b)%10 = y) :
    (q = 9 ∧ b = 0 ∧ y = 9) ∨ (q ≤ 8 ∧ y = 2*q+1+b) := by
  have hlt : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt hlt] at he
  by_cases h9 : q = 9
  · apply Or.inl
    have hb0 : b = 0 := by omega
    simp only [h9,hb0,Nat.reduceAdd,Nat.reduceMod] at he
    exact ⟨h9,hb0,he.symm⟩
  · apply Or.inr
    have hsmall : q+1 < 10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at he
    omega

private theorem zero_one_cases (q b y : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (hdiv : (q+b)/10 = 1)
    (he : q%10+(q+b)%10 = y) :
    (q = 9 ∧ b = 1 ∧ y = 9) ∨ (10 ≤ q ∧ y+20 = 2*q+b) := by
  have hq9 : 9 ≤ q := by omega
  by_cases h9 : q = 9
  · apply Or.inl
    have hb1 : b = 1 := by omega
    simp only [h9,hb1,Nat.reduceAdd,Nat.reduceMod] at he
    exact ⟨h9,hb1,he.symm⟩
  · apply Or.inr
    have hq10 : 10 ≤ q := by omega
    have hdiv0 : q/10 = 1 := by omega
    have r1 := Nat.mod_add_div q 10
    have r2 := Nat.mod_add_div (q+b) 10
    rw [hdiv0] at r1
    rw [hdiv] at r2
    exact ⟨hq10,by omega⟩

private theorem bounded_tail
    (g f e d bg bf be : Nat)
    (_hf : f ≤ 18) (_hbg : bg ≤ 1) (_hbf : bf ≤ 1) (_hbe : be ≤ 1)
    (hgmax : g ≤ 14)
    (_qg : (g+bg)/10 = 1) (_qf : (f+bf)/10 = 1)
    (_qe : (e+be)/10 = 0)
    (_eg : g%10+(g+bg)%10 = f) (_ef : (f+1)%10 = e)
    (_ee : e%10+(e+be)%10 = d) (hd : d = 0 ∨ d = 11) :
    (g = 9 ∨ g = 14) ∧ f = 9 ∧ e = 0 ∧ bg = 1 ∧ bf = 1 ∧ be = 0 := by
  have re := zero_zero_linear e be d _hbe _qe _ee
  have f9 : 9 ≤ f := by omega
  have fq : (f+1)/10 = 1 := by omega
  have rf := Nat.mod_add_div (f+1) 10
  rw [fq] at rf
  have rg := zero_one_cases g bg f (by omega) _hbg _qg _eg
  rcases hd with hd | hd
  · have ve : e = 0 := by omega
    have vf : f = 9 := by omega
    have bg1 : bg = 1 := by rcases rg with rg | rg <;> omega
    have gc : g = 9 ∨ g = 14 := by
      rcases rg with rg | rg
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact ⟨gc,vf,ve,bg1,by omega,by omega⟩
  · rcases rg with rg | rg <;> omega

private theorem growing_first_balance
    (q b p : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1) (_hp : p ≤ 1)
    (_hdiv : (q+b)/10 = p) (_he : q%10+(5+p) = 8) :
    q/10 ≤ 1 ∧ (q+b)%10+q/10 = 3+b := by
  have hp : p = 0 ∨ p = 1 := by omega
  rcases hp with hp | hp <;> omega

private theorem growing_small_after
    (q b p l d : Nat) (_hq : q ≤ 18)
    (_hb : b ≤ 1) (_hp : p ≤ 1) (_hl : l ≤ 1)
    (_hbalance : d+l = 3+p)
    (_hdiv : (q+b)/10 = p) (_he : (q+l)%10+d = 4) :
    (q+b)%10 ≤ 2 := by
  have hp : p = 0 ∨ p = 1 := by omega
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hp with hp | hp <;> rcases hl with hl | hl <;> omega

private theorem growing_survivor_after
    (q b p l d : Nat) (_hq : q ≤ 18)
    (_hb : b ≤ 1) (_hp : p ≤ 1) (_hl : l ≤ 1)
    (_hbalance : d+l = 3+p)
    (_hdiv : (q+b)/10 = p) (_he : (q+l)%10+d = 5) :
    (q+l)/10 ≤ 1 ∧ (q+b)%10+(q+l)/10 = 2+b := by
  have hp : p = 0 ∨ p = 1 := by omega
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hp with hp | hp <;> rcases hl with hl | hl <;> omega


private theorem scalar_first_H_input (q b : Nat)
    (hq : (q+b)/10 = 0) (he : q%10+5 = 9) : q = 4 := by
  have hlt : q < 10 := by omega
  rw [Nat.mod_eq_of_lt hlt] at he
  omega

private theorem scalar_second_H_bound (q eta g : Nat)
    (heta : eta ≤ 1) (he : q%10+(4+eta) = g) : g ≤ 14 := by
  have hm := Nat.mod_lt q (by decide : 0 < 10)
  omega

private theorem scalar_second_H_cases (q b eta g : Nat)
    (hq : q ≤ 18) (hb : b ≤ 1) (heta : eta ≤ 1)
    (hdiv : (q+b)/10 = eta) (he : q%10+(4+eta) = g)
    (hg : g = 9 ∨ g = 14) :
    (eta = 0 ∧ q = 5 ∧ g = 9) ∨
    (eta = 1 ∧ q = 14 ∧ g = 9) ∨
    (eta = 1 ∧ q = 9 ∧ b = 1 ∧ g = 14) := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  rcases ec with h0 | h1
  · have hlt : q < 10 := by omega
    rw [Nat.mod_eq_of_lt hlt] at he
    rcases hg with g9 | g14
    · exact Or.inl ⟨h0,by omega,g9⟩
    · omega
  · have hq9 : 9 ≤ q := by omega
    by_cases h9 : q = 9
    · have b1 : b = 1 := by omega
      have g14 : g = 14 := by
        simpa only [h9,h1,Nat.reduceMod,Nat.reduceAdd] using he.symm
      exact Or.inr (Or.inr ⟨h1,h9,b1,g14⟩)
    · have hq10 : 10 ≤ q := by omega
      have hqd : q/10 = 1 := by omega
      have hm := Nat.mod_add_div q 10
      rw [hqd] at hm
      rcases hg with g9 | g14
      · exact Or.inr (Or.inl ⟨h1,by omega,g9⟩)
      · omega

private theorem first_numbers (a b : Nat → Nat)
    (cap : ∀ r, 2 ≤ r → r < 10 → a r ≤ 18)
    (bit : ∀ r, 2 ≤ r → r < 10 → b r ≤ 1)
    (_q2 : (a 2+b 2)/10 = 0)
    (_q3 : (a 3+b 3)/10 = 1)
    (_q4 : (a 4+b 4)/10 = 1)
    (_q5 : (a 5+b 5)/10 = 1)
    (_q6 : (a 6+b 6)/10 = 0)
    (_q7 : (a 7+b 7)/10 = 1)
    (_q8 : (a 8+b 8)/10 = 1)
    (_q9 : (a 9+b 9)/10 = 0)
    (_e2 : (a 2+1)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+0)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+0)%10+(a 5+b 5)%10 = a 6)
    (_e6 : (a 6+0)%10+(5) = a 7)
    (_e7 : (a 7+0)%10+(a 7+b 7)%10 = a 8)
    (_e8 : (a 8+1)%10+(0) = a 9)
    (_e9 : (a 9+0)%10+(a 9+b 9)%10 = a 10)
    (hG : a 7 = 9) (hd : a 10 = 0 ∨ a 10 = 11) :
    a 2 = 8 ∧ a 3 = 17 ∧ a 4 = 16 ∧ a 5 = 12 ∧ a 6 = 4 ∧
    a 8 = 9 ∧ a 9 = 0 ∧ b 2 = 0 ∧ b 3 = 1 ∧ b 4 = 0 ∧
    b 5 = 0 ∧ b 7 = 1 ∧ b 8 = 1 ∧ b 9 = 0 := by
  have bc2 := bit 2 (by decide) (by decide)
  have ac3 := cap 3 (by decide) (by decide)
  have bc3 := bit 3 (by decide) (by decide)
  have ac4 := cap 4 (by decide) (by decide)
  have bc4 := bit 4 (by decide) (by decide)
  have ac5 := cap 5 (by decide) (by decide)
  have bc5 := bit 5 (by decide) (by decide)
  have ac8 := cap 8 (by decide) (by decide)
  have bc7 := bit 7 (by decide) (by decide)
  have bc8 := bit 8 (by decide) (by decide)
  have bc9 := bit 9 (by decide) (by decide)
  have v6 := scalar_first_H_input (a 6) (b 6) _q6
    (by simpa only [Nat.add_zero,hG] using _e6)
  have ri := zero_one_cases (a 5) (b 5) (a 6) ac5 bc5 _q5
    (by simpa only [Nat.add_zero] using _e5)
  have rj := zero_one_cases (a 4) (b 4) (a 5) ac4 bc4 _q4
    (by simpa only [Nat.add_zero] using _e4)
  have rk := one_one_linear (a 3) (b 3) (a 4) ac3 bc3 _q3 _e3
  have rl := one_zero_cases (a 2) (b 2) (a 3) bc2 _q2 _e2
  obtain ⟨_gc,v8,v9,b7,b8,b9⟩ := bounded_tail
    (a 7) (a 8) (a 9) (a 10) (b 7) (b 8) (b 9)
    ac8 bc7 bc8 bc9
    (by simpa only [hG] using (show 9 ≤ 14 by decide))
    _q7 _q8 _q9
    (by simpa only [Nat.add_zero] using _e7)
    (by simpa only [Nat.add_zero] using _e8)
    (by simpa only [Nat.add_zero] using _e9) hd
  clear cap bit _q2 _q3 _q4 _q5 _q6 _q7 _q8 _q9
    _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 hd hG
    ac3 ac4 ac5 ac8 bc7 bc8 bc9 _gc
  have vi : a 5 = 12 ∧ b 5 = 0 := by
    rcases ri with ri | ri <;> omega
  have vj : a 4 = 16 ∧ b 4 = 0 := by
    rcases rj with rj | rj <;> omega
  have vk : a 3 = 17 ∧ b 3 = 1 := by omega
  have vl : a 2 = 8 ∧ b 2 = 0 := by
    rcases rl with rl | rl <;> omega
  exact ⟨vl.1,vk.1,vj.1,vi.1,v6,v8,v9,vl.2,vk.2,vj.2,vi.2,b7,b8,b9⟩


private theorem first_after (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ThirdPorts s) (hH : (s 6).high = 0)
    (hG : a 7 = 9) (hb : a 10 = 0 ∨ a 10 = 11) :
    NineFirst t := by
  rcases hp with ⟨_rb,pb,_hb,_r,p,l,k,j,i,h,g,f,e⟩
  have cap : ∀ r, 2 ≤ r → r < 10 → a r ≤ 18 :=
    fun r hlo hr => (ht r (by omega) hr).1
  have bit : ∀ r, 2 ≤ r → r < 10 → (t r).high ≤ 1 :=
    fun r hlo hr => (ht r (by omega) hr).2.2.1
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
  have q6 : (a 6+(t 6).high)/10 = 0 :=
    (ht 6 (by decide) (by decide)).2.2.2.1.trans hH
  have em6 : (a 6+0)%10+(5) = a 7 :=
    emit_o (s 6) (t 6) (a 6) (a 7) 0 5
      (he 6 (by decide) (by decide)) h.1 h.2.1 (by simpa only [hH,Nat.reduceAdd] using h.2.2.2)
  have q7 : (a 7+(t 7).high)/10 = 1 :=
    (ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2.1
  have em7 : (a 7+0)%10+(a 7+(t 7).high)%10 = a 8 :=
    emit_n (s 7) (t 7) (a 7) (a 8) 0
      (he 7 (by decide) (by decide)) g.1 g.2.1
  have q8 : (a 8+(t 8).high)/10 = 1 :=
    (ht 8 (by decide) (by decide)).2.2.2.1.trans f.2.2.1
  have em8 : (a 8+1)%10+(0) = a 9 :=
    emit_o (s 8) (t 8) (a 8) (a 9) 1 0
      (he 8 (by decide) (by decide)) f.1 f.2.1 f.2.2.2
  have q9 : (a 9+(t 9).high)/10 = 0 :=
    (ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2.1
  have em9 : (a 9+0)%10+(a 9+(t 9).high)%10 = a 10 :=
    emit_n (s 9) (t 9) (a 9) (a 10) 0
      (he 9 (by decide) (by decide)) e.1 e.2.1
  obtain ⟨v2,v3,v4,v5,v6,v8,v9,b2,b3,b4,b5,b7,b8,b9⟩ :=
    first_numbers a (fun r => (t r).high) cap bit
      q2 q3 q4 q5 q6 q7 q8 q9 em2 em3 em4 em5 em6 em7 em8 em9 hG hb
  have bp := (ht 1 (by decide) (by decide)).2.2.1
  have bh := bit 6 (by decide) (by decide)
  have ep : a 1%10+(5+(s 1).high) = 8 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.1,p.2.2.2,
      Nat.add_zero,v2] using he 1 (by decide) (by decide)
  have pc := growing_first_balance (a 1) (t 1).high (s 1).high
    (ht 1 (by decide) (by decide)).1 bp pb
    (ht 1 (by decide) (by decide)).2.2.2.1 ep
  have np := (next_overflow (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans p.1
  have nlp := next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
  rw [p.2.1,Nat.add_zero] at nlp
  have ndp := next_delay (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide)) p.1
  have plow : (t 1).low ≤ 1 := by rw [nlp]; exact pc.1
  have pbal : (t 1).delay.toNat+(t 1).low = 3+(t 1).high := by
    rw [ndp,nlp]
    exact pc.2
  have n2 : Port (t 2) 0 0 0 0 :=
    next_nongrowth_port (s 2) (t 2) (a 2) 0 0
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
  have n5 : Port (t 5) 0 1 0 0 :=
    next_nongrowth_port (s 5) (t 5) (a 5) 1 0
      (ht 5 (by decide) (by decide)) i.1
      (by simp only [v5,i.2.1,Nat.reduceAdd,Nat.reduceDiv]) b5
  have n7 : Port (t 7) 0 0 1 0 :=
    next_nongrowth_port (s 7) (t 7) (a 7) 0 1
      (ht 7 (by decide) (by decide)) g.1
      (by simp only [hG,g.2.1,Nat.reduceAdd,Nat.reduceDiv]) b7
  have n9 : Port (t 9) 0 0 0 0 :=
    next_nongrowth_port (s 9) (t 9) (a 9) 0 0
      (ht 9 (by decide) (by decide)) e.1
      (by simp only [v9,e.2.1,Nat.reduceAdd,Nat.reduceDiv]) b9
  have n6 : Port (t 6) 1 0 (t 6).high (4+(t 6).high) :=
    next_growing_port (s 6) (t 6) (a 6) 0 (t 6).high (4+(t 6).high)
      (ht 6 (by decide) (by decide)) h.1
      (by simp only [v6,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) rfl
      (by rw [v6]; exact Nat.mod_eq_of_lt (by omega))
  have n8 : Port (t 8) 1 1 1 0 :=
    next_growing_port (s 8) (t 8) (a 8) 1 1 0
      (ht 8 (by decide) (by decide)) f.1
      (by simp only [v8,f.2.1,Nat.reduceAdd,Nat.reduceDiv]) b8
      (by simp only [v8,b8,Nat.reduceAdd,Nat.reduceMod])
  exact ⟨bp,plow,bh,np,pbal,n2,n3,n4,n5,n6,n7,n8,n9⟩


private def SecondCases (a b : Nat → Nat) : Prop :=
  (a 2 = 4 ∧ a 3 = 9 ∧ a 4 = 0 ∧ b 2 = 1 ∧ b 3 = 1 ∧ b 4 = 1) ∨
  (a 6 = 9 ∧ b 6 = 1) ∨
  (a 2 = 5 ∧ a 3 = 10 ∧ a 4 = 2 ∧ a 5 = 6 ∧ a 6 = 14 ∧
    a 7 = 9 ∧ b 2 = 0 ∧ b 3 = 1 ∧ b 4 = 1 ∧ b 5 = 1)

private theorem second_numbers (a b : Nat → Nat) (eta : Nat)
    (cap : ∀ r, 2 ≤ r → r < 10 → a r ≤ 18)
    (bit : ∀ r, 2 ≤ r → r < 10 → b r ≤ 1) (_heta : eta ≤ 1)
    (_q2 : (a 2+b 2)/10 = 0)
    (_q3 : (a 3+b 3)/10 = 1)
    (_q4 : (a 4+b 4)/10 = 0)
    (_q5 : (a 5+b 5)/10 = 0)
    (_q6 : (a 6+b 6)/10 = eta)
    (_q7 : (a 7+b 7)/10 = 1)
    (_q8 : (a 8+b 8)/10 = 1)
    (_q9 : (a 9+b 9)/10 = 0)
    (_e2 : (a 2+0)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+1)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+1)%10+(a 5+b 5)%10 = a 6)
    (_e6 : (a 6+0)%10+(4+eta) = a 7)
    (_e7 : (a 7+0)%10+(a 7+b 7)%10 = a 8)
    (_e8 : (a 8+1)%10+(0) = a 9)
    (_e9 : (a 9+0)%10+(a 9+b 9)%10 = a 10)
    (hd : a 10 = 0 ∨ a 10 = 11) :
    a 8 = 9 ∧ a 9 = 0 ∧ b 7 = 1 ∧ b 8 = 1 ∧ b 9 = 0 ∧
      SecondCases a b := by
  have bc2 := bit 2 (by decide) (by decide)
  have ac3 := cap 3 (by decide) (by decide)
  have bc3 := bit 3 (by decide) (by decide)
  have bc4 := bit 4 (by decide) (by decide)
  have bc5 := bit 5 (by decide) (by decide)
  have ac6 := cap 6 (by decide) (by decide)
  have bc6 := bit 6 (by decide) (by decide)
  have ac8 := cap 8 (by decide) (by decide)
  have bc7 := bit 7 (by decide) (by decide)
  have bc8 := bit 8 (by decide) (by decide)
  have bc9 := bit 9 (by decide) (by decide)
  have maxG := scalar_second_H_bound (a 6) eta (a 7) _heta
    (by simpa only [Nat.add_zero] using _e6)
  obtain ⟨gc,v8,v9,b7,b8,b9⟩ := bounded_tail
    (a 7) (a 8) (a 9) (a 10) (b 7) (b 8) (b 9)
    ac8 bc7 bc8 bc9 maxG _q7 _q8 _q9
    (by simpa only [Nat.add_zero] using _e7)
    (by simpa only [Nat.add_zero] using _e8)
    (by simpa only [Nat.add_zero] using _e9) hd
  have hc := scalar_second_H_cases (a 6) (b 6) eta (a 7)
    ac6 bc6 _heta _q6
    (by simpa only [Nat.add_zero] using _e6) gc
  have ri := one_zero_cases (a 5) (b 5) (a 6) bc5 _q5 _e5
  have rj := one_zero_cases (a 4) (b 4) (a 5) bc4 _q4 _e4
  have rk := one_one_linear (a 3) (b 3) (a 4) ac3 bc3 _q3 _e3
  have rl := zero_zero_linear (a 2) (b 2) (a 3) bc2 _q2
    (by simpa only [Nat.add_zero] using _e2)
  clear cap bit _heta _q2 _q3 _q4 _q5 _q6 _q7 _q8 _q9
    _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9 hd
    ac3 ac6 bc6 ac8 bc7 bc8 bc9 maxG gc
  refine ⟨v8,v9,b7,b8,b9,?_⟩
  rcases hc with ⟨_eta0,v6,_g9⟩ | ⟨_eta1,v6,g9⟩ | ⟨_eta1,v6,b6,_g14⟩
  · have vi : a 5 = 2 ∧ b 5 = 0 := by
      rcases ri with ri | ri <;> omega
    have vj : a 4 = 0 ∧ b 4 = 1 := by
      rcases rj with rj | rj <;> omega
    have vk : a 3 = 9 ∧ b 3 = 1 := by omega
    apply Or.inl
    exact ⟨by omega,vk.1,vj.1,by omega,vk.2,vj.2⟩
  · have vi : a 5 = 6 ∧ b 5 = 1 := by
      rcases ri with ri | ri <;> omega
    have vj : a 4 = 2 ∧ b 4 = 1 := by
      rcases rj with rj | rj <;> omega
    have vk : a 3 = 10 ∧ b 3 = 1 := by omega
    apply Or.inr
    apply Or.inr
    exact ⟨by omega,vk.1,vj.1,vi.1,v6,g9,by omega,vk.2,vj.2,vi.2⟩
  · exact Or.inr (Or.inl ⟨v6,b6⟩)


private theorem second_after (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : NineFirst s) (hb : a 10 = 0 ∨ a 10 = 11) :
    SmallAfter t ∨ HighTrapped (t 6) (t 7) ∨ NineSurvivor t := by
  rcases hp with ⟨pb,pl,hbnd,pg,pbal,l,k,j,i,h,g,f,e⟩
  have cap : ∀ r, 2 ≤ r → r < 10 → a r ≤ 18 :=
    fun r hlo hr => (ht r (by omega) hr).1
  have bit : ∀ r, 2 ≤ r → r < 10 → (t r).high ≤ 1 :=
    fun r hlo hr => (ht r (by omega) hr).2.2.1
  have q2 : (a 2+(t 2).high)/10 = 0 :=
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
  have q5 : (a 5+(t 5).high)/10 = 0 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2.1
  have em5 : (a 5+1)%10+(a 5+(t 5).high)%10 = a 6 :=
    emit_n (s 5) (t 5) (a 5) (a 6) 1
      (he 5 (by decide) (by decide)) i.1 i.2.1
  have q6 : (a 6+(t 6).high)/10 = (s 6).high :=
    (ht 6 (by decide) (by decide)).2.2.2.1
  have em6 : (a 6+0)%10+(4+(s 6).high) = a 7 :=
    emit_o (s 6) (t 6) (a 6) (a 7) 0 (4+(s 6).high)
      (he 6 (by decide) (by decide)) h.1 h.2.1 h.2.2.2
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
  obtain ⟨v8,v9,b7,b8,b9,hcases⟩ :=
    second_numbers a (fun r => (t r).high) (s 6).high cap bit hbnd
      q2 q3 q4 q5 q6 q7 q8 q9 em2 em3 em4 em5 em6 em7 em8 em9 hb
  have bp := (ht 1 (by decide) (by decide)).2.2.1
  have bh := bit 6 (by decide) (by decide)
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using
      he 1 (by decide) (by decide)
  have np := (next_overflow (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans pg
  have nlp := next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
  have ndp := next_delay (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide)) pg
  rcases hcases with hs | htcase | hv
  · rcases hs with ⟨v2,v3,_v4,b2,b3,b4⟩
    have pd := growing_small_after (a 1) (t 1).high (s 1).high
      (s 1).low (s 1).delay.toNat
      (ht 1 (by decide) (by decide)).1 bp pb pl pbal
      (ht 1 (by decide) (by decide)).2.2.2.1 (ep.trans v2)
    have pd' : (t 1).delay.toNat ≤ 2 := by rw [ndp]; exact pd
    have n2 : Port (t 2) 0 0 1 0 :=
      next_nongrowth_port (s 2) (t 2) (a 2) 0 1
        (ht 2 (by decide) (by decide)) l.1
        (by simp only [v2,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) b2
    have n3 : Port (t 3) 0 1 1 0 :=
      next_nongrowth_port (s 3) (t 3) (a 3) 1 1
        (ht 3 (by decide) (by decide)) k.1
        (by simp only [v3,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) b3
    exact Or.inl ⟨np,pd',n2,n3,b4⟩
  · rcases htcase with ⟨v6,b6⟩
    have n6 : Port (t 6) 1 0 1 0 :=
      next_growing_port (s 6) (t 6) (a 6) 0 1 0
        (ht 6 (by decide) (by decide)) h.1
        (by simp only [v6,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) b6
        (by simp only [v6,b6,Nat.reduceAdd,Nat.reduceMod])
    exact Or.inr (Or.inl ⟨n6.1,n6.2.1,n6.2.2.1,n6.2.2.2,b7⟩)
  · rcases hv with ⟨v2,v3,v4,v5,v6,v7,b2,b3,b4,b5⟩
    have pc := growing_survivor_after (a 1) (t 1).high (s 1).high
      (s 1).low (s 1).delay.toNat
      (ht 1 (by decide) (by decide)).1 bp pb pl pbal
      (ht 1 (by decide) (by decide)).2.2.2.1 (ep.trans v2)
    have plow : (t 1).low ≤ 1 := by rw [nlp]; exact pc.1
    have pbal' : (t 1).delay.toNat+(t 1).low = 2+(t 1).high := by
      rw [ndp,nlp]
      exact pc.2
    have n2 : Port (t 2) 0 0 0 0 :=
      next_nongrowth_port (s 2) (t 2) (a 2) 0 0
        (ht 2 (by decide) (by decide)) l.1
        (by simp only [v2,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) b2
    have n3 : Port (t 3) 0 1 1 0 :=
      next_nongrowth_port (s 3) (t 3) (a 3) 1 1
        (ht 3 (by decide) (by decide)) k.1
        (by simp only [v3,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) b3
    have n4 : Port (t 4) 0 0 1 0 :=
      next_nongrowth_port (s 4) (t 4) (a 4) 0 1
        (ht 4 (by decide) (by decide)) j.1
        (by simp only [v4,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) b4
    have n5 : Port (t 5) 0 0 1 0 :=
      next_nongrowth_port (s 5) (t 5) (a 5) 0 1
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
    have n6 : Port (t 6) 1 1 (t 6).high (4+(t 6).high) :=
      next_growing_port (s 6) (t 6) (a 6) 1 (t 6).high (4+(t 6).high)
        (ht 6 (by decide) (by decide)) h.1
        (by simp only [v6,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) rfl
        (by rw [v6]; omega)
    have n8 : Port (t 8) 1 1 1 0 :=
      next_growing_port (s 8) (t 8) (a 8) 1 1 0
        (ht 8 (by decide) (by decide)) f.1
        (by simp only [v8,f.2.1,Nat.reduceAdd,Nat.reduceDiv]) b8
        (by simp only [v8,b8,Nat.reduceAdd,Nat.reduceMod])
    exact Or.inr (Or.inr ⟨bp,plow,bh,np,pbal',n2,n3,n4,n5,n6,n7,n8,n9⟩)


private theorem small_after_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : SmallAfter s) : False := by
  rcases hp with ⟨pg,pd,l,k,jh⟩
  obtain ⟨_v2,v3,_b2⟩ := AZeroLowCarryPropagation.small_delay_forces_nines
    (s 1) (s 2) (s 3) (t 1) (t 2) (t 3) (a 1) (a 2) (a 3)
    (ht 1 (by decide) (by decide)) (ht 2 (by decide) (by decide))
    (ht 3 (by decide) (by decide))
    (he 1 (by decide) (by decide)) (he 2 (by decide) (by decide))
    pg (by omega) l.1 l.2.1 l.2.2.1 k.2.2.1
  have bk := (ht 3 (by decide) (by decide)).2.2.1
  have qk : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have b3 : (t 3).high = 1 := by omega
  have em3 := emit_n (s 3) (t 3) (a 3) (a 4) 1
    (he 3 (by decide) (by decide)) k.1 k.2.1
  have v4 : a 4 = 0 := by
    simpa only [v3,b3,Nat.reduceAdd,Nat.reduceMod] using em3.symm
  have bj := (ht 4 (by decide) (by decide)).2.2.1
  have qj : (a 4+(t 4).high)/10 = 1 :=
    (ht 4 (by decide) (by decide)).2.2.2.1.trans jh
  omega

/-- Three coherent columns remove the short successor. The exact second
target is either the existing H/G high trap or NineSurvivor. -/
theorem third_ports_low_H_nine_successor_cases
    (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (ht : ∀ c, c < 3 → ∀ r, 1 ≤ r → r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (he : ∀ c, c < 3 → ∀ r, 1 ≤ r → r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (hp : ThirdPorts (s 0)) (hH : (s 0 6).high = 0)
    (hG : a 0 7 = 9)
    (hbinary : ∀ c, c < 2 → a c 10 = 0 ∨ a c 10 = 11) :
    HighTrapped (s 2 6) (s 2 7) ∨ NineSurvivor (s 2) := by
  have hfirst := first_after (s 0) (s 1) (a 0)
    (ht 0 (by decide)) (he 0 (by decide))
    hp hH hG (hbinary 0 (by decide))
  have hsecond := second_after (s 1) (s 2) (a 1)
    (ht 1 (by decide)) (he 1 (by decide))
    hfirst (hbinary 1 (by decide))
  rcases hsecond with hsmall | htrap | hsurvive
  · exact False.elim (small_after_impossible (s 2) (s 3) (a 2)
      (ht 2 (by decide)) (he 2 (by decide)) hsmall)
  · exact Or.inl htrap
  · exact Or.inr hsurvive

#print axioms third_ports_low_H_nine_successor_cases
end Direct196Overflow.AZeroLowGThirdNine


/- Additive interface for the same first-column tuple used below.
The earlier classifier and its proof remain byte for byte above. -/
namespace Direct196Overflow.AZeroLowGThirdNine
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGControlContinuation
set_option autoImplicit false
set_option Elab.async false

/-- Public name for the unchanged first-column balance3 profile. -/
def FirstNinePorts (s : Nat → State) : Prop := NineFirst s

theorem third_ports_low_H_nine_first_ports
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ThirdPorts s) (hH : (s 6).high = 0)
    (hG : a 7 = 9) (hb : a 10 = 0 ∨ a 10 = 11) :
    FirstNinePorts t := by
  exact first_after s t a ht he hp hH hG hb

#print axioms third_ports_low_H_nine_first_ports
end Direct196Overflow.AZeroLowGThirdNine


/- Additive same-column interface for the unresolved NineSurvivor.
The earlier sources and their public proofs are unchanged above. -/
namespace Direct196Overflow.AZeroLowGThirdNine
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
set_option autoImplicit false
set_option Elab.async false

private theorem survivor_H_nine (q b eta g : Nat)
    (_hq : q ≤ 17) (_hb : b ≤ 1) (heta : eta ≤ 1)
    (_hdiv : (q+b)/10 = eta)
    (he : (q+1)%10+(4+eta) = g) (hg : g = 9 ∨ g = 14) :
    g = 9 ∧ q = 4+9*eta := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  rcases ec with e0 | e1
  · have hq9 : q ≤ 9 := by omega
    by_cases h9 : q = 9
    · have hz : (q+1)%10 = 0 := by
        simp only [h9,Nat.reduceAdd,Nat.reduceMod]
      rcases hg with hg | hg <;> omega
    · have hlt : q+1 < 10 := by omega
      rw [Nat.mod_eq_of_lt hlt] at he
      rcases hg with hg | hg <;> omega
  · have hq9 : 9 ≤ q := by omega
    have hdiv : (q+1)/10 = 1 := by omega
    have hr := Nat.mod_add_div (q+1) 10
    rw [hdiv] at hr
    rcases hg with hg | hg <;> omega


private theorem scalar_survivor_zero_one_bound (q b y : Nat)
    (hq : q ≤ 18) (hb : b ≤ 1)
    (hc : (q = 9 ∧ b = 1 ∧ y = 9) ∨
      (10 ≤ q ∧ y+20 = 2*q+b)) : y ≤ 17 := by
  rcases hc with corner | linear <;> omega

private theorem scalar_survivor_I_input (q b eta : Nat)
    (hb : b ≤ 1) (heta : eta ≤ 1)
    (hc : (q = 9 ∧ b = 1 ∧ 4+9*eta = 9) ∨
      (10 ≤ q ∧ (4+9*eta)+20 = 2*q+b)) :
    q = 12+4*eta ∧ b = eta := by
  have cases : eta = 0 ∨ eta = 1 := by omega
  rcases cases with zero | one
  all_goals rcases hc with corner | linear
  all_goals exact ⟨by omega,by omega⟩

private theorem scalar_survivor_J_input (q b eta : Nat)
    (hb : b ≤ 1) (heta : eta ≤ 1)
    (hc : (q = 9 ∧ b = 1 ∧ 12+4*eta = 9) ∨
      (10 ≤ q ∧ (12+4*eta)+20 = 2*q+b)) :
    q = 16+2*eta ∧ b = 0 := by
  have cases : eta = 0 ∨ eta = 1 := by omega
  rcases cases with zero | one
  all_goals rcases hc with corner | linear
  all_goals exact ⟨by omega,by omega⟩

private theorem scalar_survivor_K_input (q b eta : Nat)
    (hb : b ≤ 1) (heta : eta ≤ 1)
    (he : (16+2*eta)+19 = 2*q+b) :
    q = 17+eta ∧ b = 1 := by
  have cases : eta = 0 ∨ eta = 1 := by omega
  rcases cases with zero | one
  all_goals exact ⟨by omega,by omega⟩

private theorem scalar_survivor_L_input (q b eta : Nat)
    (hb : b ≤ 1) (heta : eta ≤ 1)
    (he : 17+eta = 2*q+b) :
    q = 8+eta ∧ b+eta = 1 := by
  have cases : eta = 0 ∨ eta = 1 := by omega
  rcases cases with zero | one
  all_goals exact ⟨by omega,by omega⟩

private theorem survivor_suffix_inputs (a b : Nat → Nat) (eta : Nat)
    (heta : eta ≤ 1)
    (cap : ∀ r, 2 ≤ r → r < 10 → a r ≤ 18)
    (bit : ∀ r, 2 ≤ r → r < 10 → b r ≤ 1)
    (q2 : (a 2+b 2)/10 = 0)
    (q3 : (a 3+b 3)/10 = 1)
    (q4 : (a 4+b 4)/10 = 1)
    (q5 : (a 5+b 5)/10 = 1)
    (q6 : (a 6+b 6)/10 = eta)
    (q7 : (a 7+b 7)/10 = 1)
    (q8 : (a 8+b 8)/10 = 1)
    (q9 : (a 9+b 9)/10 = 0)
    (e2 : a 2%10+(a 2+b 2)%10 = a 3)
    (e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (e4 : a 4%10+(a 4+b 4)%10 = a 5)
    (e5 : a 5%10+(a 5+b 5)%10 = a 6)
    (e6 : (a 6+1)%10+(4+eta) = a 7)
    (e7 : a 7%10+(a 7+b 7)%10 = a 8)
    (e8 : (a 8+1)%10 = a 9)
    (e9 : a 9%10+(a 9+b 9)%10 = a 10)
    (hb : a 10 = 0 ∨ a 10 = 11) :
    a 2 = 8+eta ∧ a 3 = 17+eta ∧ a 4 = 16+2*eta ∧
    a 5 = 12+4*eta ∧ a 6 = 4+9*eta ∧ a 7 = 9 ∧
    a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0 ∧
    b 2+eta = 1 ∧ b 3 = 1 ∧ b 4 = 0 ∧ b 5 = eta ∧
    b 7 = 1 ∧ b 8 = 1 ∧ b 9 = 0 := by
  have ac3 := cap 3 (by decide) (by decide)
  have ac4 := cap 4 (by decide) (by decide)
  have ac5 := cap 5 (by decide) (by decide)
  have ac8 := cap 8 (by decide) (by decide)
  have bc2 := bit 2 (by decide) (by decide)
  have bc3 := bit 3 (by decide) (by decide)
  have bc4 := bit 4 (by decide) (by decide)
  have bc5 := bit 5 (by decide) (by decide)
  have bc6 := bit 6 (by decide) (by decide)
  have bc7 := bit 7 (by decide) (by decide)
  have bc8 := bit 8 (by decide) (by decide)
  have bc9 := bit 9 (by decide) (by decide)
  have hgmax : a 7 ≤ 14 :=
    scalar_second_H_bound (a 6+1) eta (a 7) heta e6
  obtain ⟨gc,v8,v9,b7,b8,b9⟩ :=
    bounded_tail (a 7) (a 8) (a 9) (a 10) (b 7) (b 8) (b 9)
      ac8 bc7 bc8 bc9 hgmax q7 q8 q9 e7 e8 e9 hb
  have ri := zero_one_cases (a 5) (b 5) (a 6) ac5 bc5 q5 e5
  have hHcap : a 6 ≤ 17 :=
    scalar_survivor_zero_one_bound (a 5) (b 5) (a 6) ac5 bc5 ri
  obtain ⟨v7,v6⟩ :=
    survivor_H_nine (a 6) (b 6) eta (a 7) hHcap bc6 heta q6 e6 gc
  have vi : a 5 = 12+4*eta ∧ b 5 = eta :=
    scalar_survivor_I_input (a 5) (b 5) eta bc5 heta
      (by simpa only [v6] using ri)
  have rj := zero_one_cases (a 4) (b 4) (a 5) ac4 bc4 q4 e4
  have vj : a 4 = 16+2*eta ∧ b 4 = 0 :=
    scalar_survivor_J_input (a 4) (b 4) eta bc4 heta
      (by simpa only [vi.1] using rj)
  have rk := one_one_linear (a 3) (b 3) (a 4) ac3 bc3 q3 e3
  have vk : a 3 = 17+eta ∧ b 3 = 1 :=
    scalar_survivor_K_input (a 3) (b 3) eta bc3 heta
      (by simpa only [vj.1] using rk)
  have rl := zero_zero_linear (a 2) (b 2) (a 3) bc2 q2 e2
  have vl : a 2 = 8+eta ∧ b 2+eta = 1 :=
    scalar_survivor_L_input (a 2) (b 2) eta bc2 heta
      (by simpa only [vk.1] using rl)
  have v10 : a 10 = 0 := by
    simpa only [v9,b9,Nat.reduceAdd,Nat.reduceMod] using e9.symm
  exact ⟨vl.1,vk.1,vj.1,vi.1,v6,v7,v8,v9,v10,
    vl.2,vk.2,vj.2,vi.2,b7,b8,b9⟩


/-- The next binary column of NineSurvivor forces these coefficients
and inward ports on the same ten-row path. No independent upper-row
selection or eventual exclusion is supplied. -/
theorem nine_survivor_next_inputs
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : NineSurvivor s) (hb : a 10 = 0 ∨ a 10 = 11) :
    a 2 = 8+(s 6).high ∧ a 3 = 17+(s 6).high ∧
    a 4 = 16+2*(s 6).high ∧ a 5 = 12+4*(s 6).high ∧
    a 6 = 4+9*(s 6).high ∧ a 7 = 9 ∧ a 8 = 9 ∧
    a 9 = 0 ∧ a 10 = 0 ∧
    (t 2).high+(s 6).high = 1 ∧ (t 3).high = 1 ∧
    (t 4).high = 0 ∧ (t 5).high = (s 6).high ∧
    (t 7).high = 1 ∧ (t 8).high = 1 ∧ (t 9).high = 0 := by
  rcases hp with ⟨_phi,_plo,hhi,_pg,_pb,l,k,j,i,h,g,f,e⟩
  have cap : ∀ r, 2 ≤ r → r < 10 → a r ≤ 18 :=
    fun r _hrlo hr => (ht r hr).1
  have bit : ∀ r, 2 ≤ r → r < 10 → (t r).high ≤ 1 :=
    fun r _hrlo hr => (ht r hr).2.2.1
  have q2 := (ht 2 (by decide)).2.2.2.1.trans l.2.2.1
  have q3 := (ht 3 (by decide)).2.2.2.1.trans k.2.2.1
  have q4 := (ht 4 (by decide)).2.2.2.1.trans j.2.2.1
  have q5 := (ht 5 (by decide)).2.2.2.1.trans i.2.2.1
  have q6 := (ht 6 (by decide)).2.2.2.1
  have q7 := (ht 7 (by decide)).2.2.2.1.trans g.2.2.1
  have q8 := (ht 8 (by decide)).2.2.2.1.trans f.2.2.1
  have q9 := (ht 9 (by decide)).2.2.2.1.trans e.2.2.1
  have e2 := emit_n (s 2) (t 2) (a 2) (a 3) 0
    (he 2 (by decide)) l.1 l.2.1
  have e3 := emit_n (s 3) (t 3) (a 3) (a 4) 1
    (he 3 (by decide)) k.1 k.2.1
  have e4 := emit_n (s 4) (t 4) (a 4) (a 5) 0
    (he 4 (by decide)) j.1 j.2.1
  have e5 := emit_n (s 5) (t 5) (a 5) (a 6) 0
    (he 5 (by decide)) i.1 i.2.1
  have e6 := emit_o (s 6) (t 6) (a 6) (a 7) 1 (4+(s 6).high)
    (he 6 (by decide)) h.1 h.2.1 h.2.2.2
  have e7 := emit_n (s 7) (t 7) (a 7) (a 8) 0
    (he 7 (by decide)) g.1 g.2.1
  have e8 := emit_o (s 8) (t 8) (a 8) (a 9) 1 0
    (he 8 (by decide)) f.1 f.2.1 f.2.2.2
  have e9 := emit_n (s 9) (t 9) (a 9) (a 10) 0
    (he 9 (by decide)) e.1 e.2.1
  exact survivor_suffix_inputs a (fun r => (t r).high) (s 6).high hhi
    cap bit q2 q3 q4 q5 q6 q7 q8 q9
    (by simpa only [Nat.add_zero] using e2) e3
    (by simpa only [Nat.add_zero] using e4)
    (by simpa only [Nat.add_zero] using e5) e6
    (by simpa only [Nat.add_zero] using e7)
    (by simpa only [Nat.add_zero] using e8)
    (by simpa only [Nat.add_zero] using e9) hb

#print axioms nine_survivor_next_inputs
end Direct196Overflow.AZeroLowGThirdNine

/- Additive public delegation for the existing bounded G01/F110/E00 tail. -/
namespace Direct196Overflow.AZeroLowGThirdNine
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

theorem bounded_zero_one_tail
    (g f e d bg bf be : Nat)
    (hf : f ≤ 18) (hbg : bg ≤ 1) (hbf : bf ≤ 1) (hbe : be ≤ 1)
    (hgmax : g ≤ 14)
    (qg : (g+bg)/10 = 1) (qf : (f+bf)/10 = 1)
    (qe : (e+be)/10 = 0)
    (eg : g%10+(g+bg)%10 = f) (ef : (f+1)%10 = e)
    (ee : e%10+(e+be)%10 = d) (hd : d = 0 ∨ d = 11) :
    (g = 9 ∨ g = 14) ∧ f = 9 ∧ e = 0 ∧ bg = 1 ∧ bf = 1 ∧ be = 0 := by
  exact bounded_tail g f e d bg bf be hf hbg hbf hbe hgmax qg qf qe eg ef ee hd

#print axioms bounded_zero_one_tail
end Direct196Overflow.AZeroLowGThirdNine

/- Additive public delegation for the existing bounded H-low1 balance5 step. -/
namespace Direct196Overflow.AZeroLowGThirdNine
set_option autoImplicit false
set_option Elab.async false

theorem bounded_low_one_H_nine (q b eta g : Nat)
    (hq : q ≤ 17) (hb : b ≤ 1) (heta : eta ≤ 1)
    (hdiv : (q+b)/10 = eta)
    (he : (q+1)%10+(4+eta) = g) (hg : g = 9 ∨ g = 14) :
    g = 9 ∧ q = 4+9*eta := by
  exact survivor_H_nine q b eta g hq hb heta hdiv he hg

#print axioms bounded_low_one_H_nine
end Direct196Overflow.AZeroLowGThirdNine
