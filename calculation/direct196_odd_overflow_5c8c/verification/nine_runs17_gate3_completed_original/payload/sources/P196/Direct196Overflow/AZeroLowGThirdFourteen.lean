import P196.Direct196Overflow.AZeroLowGControlContinuation
import P196.Direct196Overflow.AZeroBinaryTailForcing

/-!
Conditional three-column obstruction for ThirdPorts with current H high0
and first G input14. Every target tuple is the next source tuple.
The first-G9/H4 continuation is deliberately left unresolved.
In the second H7/G16 arm, the next G high bit is1, not0.
The final argument uses the retained upstream P/L/K/J/I ports;
no false G10 tail shortcut is used.
-/
namespace Direct196Overflow.AZeroLowGThirdFourteen
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroBinaryTailForcing
set_option autoImplicit false
set_option Elab.async false

private def CommonTail (s : Nat → State) : Prop :=
  Port (s 6) 1 0 0 9 ∧ Port (s 7) 0 1 1 0 ∧
  Port (s 8) 1 1 1 0 ∧ Port (s 9) 0 0 0 0

private def ShortOne (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).delay.toNat ≤ 2 ∧
  Port (s 2) 0 0 1 0 ∧ Port (s 3) 0 1 0 0 ∧
  Port (s 4) 0 0 1 0 ∧ Port (s 5) 0 0 1 0 ∧ CommonTail s

private def ShortTwo (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ (s 1).delay.toNat ≤ 3 ∧
  Port (s 2) 0 0 1 0 ∧ Port (s 3) 0 1 1 0 ∧
  Port (s 4) 0 1 1 0 ∧ Port (s 5) 0 0 1 0 ∧ CommonTail s

private def LongAfter (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧
  (((s 1).low = 0 ∧ (s 1).delay.toNat = 3+(s 1).high) ∨
   ((s 1).low = 1 ∧ (s 1).delay.toNat = 2+(s 1).high)) ∧
  Port (s 2) 0 0 1 0 ∧ Port (s 3) 0 1 0 0 ∧
  Port (s 4) 0 1 0 0 ∧ Port (s 5) 0 1 1 0 ∧ CommonTail s

private def FiveAfter (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ 7 ≤ (s 1).delay.toNat ∧
  Port (s 2) 0 1 0 0 ∧ Port (s 3) 0 0 0 0 ∧
  Port (s 4) 0 0 1 0 ∧ (s 5).high = 0

private def SevenAfter (s : Nat → State) : Prop :=
  (s 1).overflow = 1 ∧ 7 ≤ (s 1).delay.toNat ∧
  Port (s 2) 0 1 0 0 ∧ Port (s 3) 0 0 1 0 ∧
  Port (s 4) 0 0 0 0 ∧ (s 5).high = 0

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



private theorem scalar_n00 (x b z : Nat)
    (_hb : b ≤ 1) (hq : (x+b)/10 = 0)
    (he : (x+0)%10+(x+b)%10 = z) :
    2*x+b = z := by
  have hx : x < 10 := by omega
  have hxb : x+b < 10 := by omega
  simp only [Nat.add_zero,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hxb] at he
  omega

private theorem scalar_n10 (x b z : Nat)
    (_hb : b ≤ 1) (hq : (x+b)/10 = 0)
    (he : (x+1)%10+(x+b)%10 = z) :
    (x = 9 ∧ b = 0 ∧ z = 9) ∨ (x ≤ 8 ∧ 2*x+1+b = z) := by
  have bound : x ≤ 9 := by omega
  by_cases hx : x = 9
  · have hb0 : b = 0 := by omega
    have hz : z = 9 := by
      simpa only [hx,hb0,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod,
        Nat.zero_add] using he.symm
    exact Or.inl ⟨hx,hb0,hz⟩
  · have hx1 : x+1 < 10 := by omega
    have hxb : x+b < 10 := by omega
    rw [Nat.mod_eq_of_lt hx1,Nat.mod_eq_of_lt hxb] at he
    exact Or.inr ⟨by omega,by omega⟩

private theorem scalar_n01 (x b z : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hq : (x+b)/10 = 1)
    (he : (x+0)%10+(x+b)%10 = z) :
    (x = 9 ∧ b = 1 ∧ z = 9) ∨ (10 ≤ x ∧ 2*x+b = z+20) := by
  have lower : 9 ≤ x := by omega
  by_cases h9 : x = 9
  · have hb1 : b = 1 := by omega
    have hz : z = 9 := by
      simpa only [h9,hb1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
        using he.symm
    exact Or.inl ⟨h9,hb1,hz⟩
  · have xd : x/10 = 1 := by omega
    have xr := Nat.mod_add_div x 10
    have br := Nat.mod_add_div (x+b) 10
    simp only [Nat.add_zero] at he
    exact Or.inr ⟨by omega,by omega⟩

private theorem scalar_n11 (x b z : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hq : (x+b)/10 = 1)
    (he : (x+1)%10+(x+b)%10 = z) :
    2*x+1+b = z+20 := by
  have xd : (x+1)/10 = 1 := by omega
  have xr := Nat.mod_add_div (x+1) 10
  have br := Nat.mod_add_div (x+b) 10
  omega

private theorem scalar_first_H (x b : Nat)
    (hq : (x+b)/10 = 0) (he : (x+0)%10+5 = 14) :
    x = 9 := by
  have hx : x < 10 := by omega
  simp only [Nat.add_zero,Nat.mod_eq_of_lt hx] at he
  omega

private theorem scalar_first_tail (x b c : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1) (hq : (x+c)/10 = 1)
    (he : (14+0)%10+(14+b)%10 = x) :
    x = 9 ∧ b = 1 ∧ c = 1 := by
  have bd : (14+b)/10 = 1 := by omega
  have br := Nat.mod_add_div (14+b) 10
  simp only [Nat.reduceAdd,Nat.reduceMod] at he
  omega

private theorem scalar_first_P (x b p z : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hp : p ≤ 1)
    (hq : (x+b)/10 = p) (he : (x+0)%10+(5+p) = z)
    (_hz0 : 6 ≤ z) (hz1 : z ≤ 8) :
    x+5 = z+9*p := by
  have pcases : p = 0 ∨ p = 1 := by omega
  rcases pcases with p0 | p1
  · have xl : x < 10 := by omega
    simp only [Nat.add_zero,Nat.mod_eq_of_lt xl,p0] at he
    omega
  · have lower : 9 ≤ x := by omega
    have not_nine : x ≠ 9 := by
      intro x9
      simp only [x9,p1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at he
      omega
    have xd : x/10 = 1 := by omega
    have xr := Nat.mod_add_div x 10
    simp only [Nat.add_zero,p1] at he
    omega

private def FirstNumbers (a b : Nat → Nat) (p : Nat) : Prop :=
  a 6 = 9 ∧ a 7 = 14 ∧ a 8 = 9 ∧ a 9 = 0 ∧
  b 6 = 0 ∧ b 7 = 1 ∧ b 8 = 1 ∧ b 9 = 0 ∧
  ((((a 1 = 1 ∧ p = 0) ∨ (a 1 = 10 ∧ p = 1)) ∧
    a 2 = 6 ∧ a 3 = 14 ∧ a 4 = 9 ∧ a 5 = 9 ∧
    b 2 = 1 ∧ b 3 = 0 ∧ b 4 = 1 ∧ b 5 = 1) ∨
   (((a 1 = 2 ∧ p = 0) ∨ (a 1 = 11 ∧ p = 1)) ∧
    a 2 = 7 ∧ a 3 = 16 ∧ a 4 = 14 ∧ a 5 = 9 ∧
    b 2 = 1 ∧ b 3 = 1 ∧ b 4 = 1 ∧ b 5 = 1) ∨
   (((a 1 = 3 ∧ p = 0) ∨ (a 1 = 12 ∧ p = 1)) ∧
    a 2 = 8 ∧ a 3 = 18 ∧ a 4 = 17 ∧ a 5 = 14 ∧
    b 2 = 1 ∧ b 3 = 0 ∧ b 4 = 0 ∧ b 5 = 1))

private theorem first_numbers (a b : Nat → Nat) (p : Nat)
    (cap : ∀ r, 1 ≤ r → r < 10 → a r ≤ 18)
    (bit : ∀ r, 1 ≤ r → r < 10 → b r ≤ 1)
    (_hp : p ≤ 1)
    (_q1 : (a 1+b 1)/10 = p)
    (_q2 : (a 2+b 2)/10 = 0)
    (_q3 : (a 3+b 3)/10 = 1)
    (_q4 : (a 4+b 4)/10 = 1)
    (_q5 : (a 5+b 5)/10 = 1)
    (_q6 : (a 6+b 6)/10 = 0)
    (_q7 : (a 7+b 7)/10 = 1)
    (_q8 : (a 8+b 8)/10 = 1)
    (_q9 : (a 9+b 9)/10 = 0)
    (_e1 : (a 1+0)%10+(5+p) = a 2)
    (_e2 : (a 2+1)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+0)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+0)%10+(a 5+b 5)%10 = a 6)
    (_e6 : (a 6+0)%10+(5) = a 7)
    (_e7 : (a 7+0)%10+(a 7+b 7)%10 = a 8)
    (_e8 : (a 8+1)%10+(0) = a 9)
    (_e9 : (a 9+0)%10+(a 9+b 9)%10 = a 10)
    (_hG : a 7 = 14) (hd : a 10 = 0 ∨ a 10 = 11) : FirstNumbers a b p := by
  have bc1 := bit 1 (by decide) (by decide)
  have bc2 := bit 2 (by decide) (by decide)
  have bc3 := bit 3 (by decide) (by decide)
  have bc4 := bit 4 (by decide) (by decide)
  have bc5 := bit 5 (by decide) (by decide)
  have bc7 := bit 7 (by decide) (by decide)
  have bc8 := bit 8 (by decide) (by decide)
  have bc9 := bit 9 (by decide) (by decide)
  have n2 := scalar_n10 (a 2) (b 2) (a 3) bc2 _q2 _e2
  have n3 := scalar_n11 (a 3) (b 3) (a 4)
    (cap 3 (by decide) (by decide)) bc3 _q3 _e3
  have n4 := scalar_n01 (a 4) (b 4) (a 5)
    (cap 4 (by decide) (by decide)) bc4 _q4 _e4
  have n5 := scalar_n01 (a 5) (b 5) (a 6)
    (cap 5 (by decide) (by decide)) bc5 _q5 _e5
  have n9 := scalar_n00 (a 9) (b 9) (a 10) bc9 _q9 _e9
  have v6 := scalar_first_H (a 6) (b 6) _q6
    (by simpa only [_hG] using _e6)
  have tail := scalar_first_tail (a 8) (b 7) (b 8) bc7 bc8 _q8
    (by simpa only [_hG] using _e7)
  have v8 : a 8 = 9 := tail.1
  have v9 : a 9 = 0 := by
    simpa only [v8,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using _e8.symm
  have qb6 : (9+b 6)/10 = 0 := by simpa only [v6] using _q6
  have pnorm : ∀ y, a 2 = y → 6 ≤ y → y ≤ 8 → a 1+5 = y+9*p := by
    intro y hy hlo hhi
    exact scalar_first_P (a 1) (b 1) p y
      (cap 1 (by decide) (by decide)) bc1 _hp _q1
      (by simpa only [hy] using _e1) hlo hhi
  clear cap bit _q1 _q2 _q3 _q4 _q5 _q6 _q7 _q8 _q9
    _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8 _e9
  have hI : a 5 = 9 ∨ a 5 = 14 := by
    rcases n5 with exceptional | ordinary <;> omega
  have hpbit : p = 0 ∨ p = 1 := by omega
  unfold FirstNumbers
  refine ⟨v6,_hG,v8,v9,?_,tail.2.1,tail.2.2,?_,?_⟩
  · omega
  · rcases hd with zero | eleven <;> omega
  · rcases hI with hi9 | hi14
    · have hJ : a 4 = 9 ∨ a 4 = 14 := by
        rcases n4 with exceptional | ordinary <;> omega
      rcases hJ with hj9 | hj14
      · have v3 : a 3 = 14 := by omega
        have v2 : a 2 = 6 := by
          rcases n2 with exceptional | ordinary <;> omega
        have peq := pnorm 6 v2 (by decide) (by decide)
        have pp : (a 1 = 1 ∧ p = 0) ∨ (a 1 = 10 ∧ p = 1) := by
          rcases hpbit with p0 | p1
          · exact Or.inl ⟨by omega,p0⟩
          · exact Or.inr ⟨by omega,p1⟩
        exact Or.inl ⟨pp,v2,v3,hj9,hi9,
          by omega,by omega,by omega,by omega⟩
      · have v3 : a 3 = 16 := by omega
        have v2 : a 2 = 7 := by
          rcases n2 with exceptional | ordinary <;> omega
        have peq := pnorm 7 v2 (by decide) (by decide)
        have pp : (a 1 = 2 ∧ p = 0) ∨ (a 1 = 11 ∧ p = 1) := by
          rcases hpbit with p0 | p1
          · exact Or.inl ⟨by omega,p0⟩
          · exact Or.inr ⟨by omega,p1⟩
        exact Or.inr (Or.inl ⟨pp,v2,v3,hj14,hi9,
          by omega,by omega,by omega,by omega⟩)
    · have v4 : a 4 = 17 := by
        rcases n4 with exceptional | ordinary <;> omega
      have v3 : a 3 = 18 := by omega
      have v2 : a 2 = 8 := by
        rcases n2 with exceptional | ordinary <;> omega
      have peq := pnorm 8 v2 (by decide) (by decide)
      have pp : (a 1 = 3 ∧ p = 0) ∨ (a 1 = 12 ∧ p = 1) := by
        rcases hpbit with p0 | p1
        · exact Or.inl ⟨by omega,p0⟩
        · exact Or.inr ⟨by omega,p1⟩
      exact Or.inr (Or.inr ⟨pp,v2,v3,v4,hi14,
        by omega,by omega,by omega,by omega⟩)

private theorem first_after (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ThirdPorts s) (hH : (s 6).high = 0)
    (hG : a 7 = 14) (hb : a 10 = 0 ∨ a 10 = 11) :
    ShortOne t ∨ ShortTwo t ∨ LongAfter t := by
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
  have q6 : (a 6+(t 6).high)/10 = 0 :=
    (ht 6 (by decide) (by decide)).2.2.2.1.trans hH
  have em6 : (a 6+0)%10+(5) = a 7 :=
    emit_o (s 6) (t 6) (a 6) (a 7) 0 (5)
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
    q1 q2 q3 q4 q5 q6 q7 q8 q9 em1 em2 em3 em4 em5 em6 em7 em8 em9 hG hb
  rcases hn with ⟨v6,v7,v8,v9,b6,b7,b8,b9,hcases⟩
  have n6 : Port (t 6) 1 0 0 9 :=
    next_growing_port (s 6) (t 6) (a 6) 0 0 9
      (ht 6 (by decide) (by decide)) h.1
      (by simp only [v6,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) b6
      (by simp only [v6,b6,Nat.reduceAdd,Nat.reduceMod])
  have n7 : Port (t 7) 0 1 1 0 :=
    next_nongrowth_port (s 7) (t 7) (a 7) 1 1
      (ht 7 (by decide) (by decide)) g.1
      (by simp only [v7,g.2.1,Nat.reduceAdd,Nat.reduceDiv]) b7
  have n8 : Port (t 8) 1 1 1 0 :=
    next_growing_port (s 8) (t 8) (a 8) 1 1 0
      (ht 8 (by decide) (by decide)) f.1
      (by simp only [v8,f.2.1,Nat.reduceAdd,Nat.reduceDiv]) b8
      (by simp only [v8,b8,Nat.reduceAdd,Nat.reduceMod])
  have n9 : Port (t 9) 0 0 0 0 :=
    next_nongrowth_port (s 9) (t 9) (a 9) 0 0
      (ht 9 (by decide) (by decide)) e.1
      (by simp only [v9,e.2.1,Nat.reduceAdd,Nat.reduceDiv]) b9
  have tail : CommonTail t := ⟨n6,n7,n8,n9⟩
  have np := (next_overflow (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans p.1
  have ndp := next_delay (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide)) p.1
  have nlp := next_low (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))
  rw [p.2.1] at nlp
  have bp := bit 1 (by decide) (by decide)

  rcases hcases with ha | hb | hc
  · rcases ha with ⟨pp,v2,v3,v4,v5,b2,b3,b4,b5⟩
    have n2 : Port (t 2) 0 0 1 0 :=
      next_nongrowth_port (s 2) (t 2) (a 2) 0 1
        (ht 2 (by decide) (by decide)) l.1
        (by simp only [v2,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) b2
    have n3 : Port (t 3) 0 1 0 0 :=
      next_nongrowth_port (s 3) (t 3) (a 3) 1 0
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
    have pd : (t 1).delay.toNat ≤ 2 := by
      rcases pp with ⟨v1,_p0⟩ | ⟨v1,_p1⟩ <;> omega
    apply Or.inl
    exact ⟨np,pd,n2,n3,n4,n5,tail⟩
  · rcases hb with ⟨pp,v2,v3,v4,v5,b2,b3,b4,b5⟩
    have n2 : Port (t 2) 0 0 1 0 :=
      next_nongrowth_port (s 2) (t 2) (a 2) 0 1
        (ht 2 (by decide) (by decide)) l.1
        (by simp only [v2,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) b2
    have n3 : Port (t 3) 0 1 1 0 :=
      next_nongrowth_port (s 3) (t 3) (a 3) 1 1
        (ht 3 (by decide) (by decide)) k.1
        (by simp only [v3,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) b3
    have n4 : Port (t 4) 0 1 1 0 :=
      next_nongrowth_port (s 4) (t 4) (a 4) 1 1
        (ht 4 (by decide) (by decide)) j.1
        (by simp only [v4,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) b4
    have n5 : Port (t 5) 0 0 1 0 :=
      next_nongrowth_port (s 5) (t 5) (a 5) 0 1
        (ht 5 (by decide) (by decide)) i.1
        (by simp only [v5,i.2.1,Nat.reduceAdd,Nat.reduceDiv]) b5
    have pd : (t 1).delay.toNat ≤ 3 := by
      rcases pp with ⟨v1,_p0⟩ | ⟨v1,_p1⟩ <;> omega
    apply Or.inr
    apply Or.inl
    exact ⟨np,pd,n2,n3,n4,n5,tail⟩
  · rcases hc with ⟨pp,v2,v3,v4,v5,b2,b3,b4,b5⟩
    have n2 : Port (t 2) 0 0 1 0 :=
      next_nongrowth_port (s 2) (t 2) (a 2) 0 1
        (ht 2 (by decide) (by decide)) l.1
        (by simp only [v2,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) b2
    have n3 : Port (t 3) 0 1 0 0 :=
      next_nongrowth_port (s 3) (t 3) (a 3) 1 0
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
    have pf : ((t 1).low = 0 ∧ (t 1).delay.toNat = 3+(t 1).high) ∨
        ((t 1).low = 1 ∧ (t 1).delay.toNat = 2+(t 1).high) := by
      rcases pp with ⟨v1,_p0⟩ | ⟨v1,_p1⟩
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    apply Or.inr
    apply Or.inr
    exact ⟨np,pf,n2,n3,n4,n5,tail⟩

private theorem common_H_inputs (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : CommonTail s) (hb : a 10 = 0 ∨ a 10 = 11) :
    a 6 = 5 ∨ a 6 = 7 := by
  rcases hp with ⟨h,g,f,e⟩
  have hg := terminal_three_inputs_public
    (s 7) (s 8) (s 9) (t 7) (t 8) (t 9) (a 7) (a 8) (a 9) (a 10)
    (ht 7 (by decide) (by decide)) (ht 8 (by decide) (by decide))
    (ht 9 (by decide) (by decide))
    (he 7 (by decide) (by decide)) (he 8 (by decide) (by decide))
    (he 9 (by decide) (by decide))
    ⟨g.1,g.2.1,g.2.2.1⟩ f ⟨e.1,e.2.1,e.2.2.1⟩ hb
  have q6 : (a 6+(t 6).high)/10 = 0 :=
    (ht 6 (by decide) (by decide)).2.2.2.1.trans h.2.2.1
  have em6 := emit_o (s 6) (t 6) (a 6) (a 7) 0 9
    (he 6 (by decide) (by decide)) h.1 h.2.1 h.2.2.2
  rcases hg with hg14 | hg16
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem short_1_numbers (a b : Nat → Nat)
    (cap : ∀ r, 2 ≤ r → r < 6 → a r ≤ 18)
    (bit : ∀ r, 2 ≤ r → r < 6 → b r ≤ 1)
    (_q2 : (a 2+b 2)/10 = 1)
    (_q3 : (a 3+b 3)/10 = 0)
    (_q4 : (a 4+b 4)/10 = 1)
    (_q5 : (a 5+b 5)/10 = 1)
    (_e2 : (a 2+0)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+0)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+0)%10+(a 5+b 5)%10 = a 6)
    (hH : a 6 = 5 ∨ a 6 = 7) : a 2 = 13 := by
  have ac2 := cap 2 (by decide) (by decide)
  have bc2 := bit 2 (by decide) (by decide)
  have ac3 := cap 3 (by decide) (by decide)
  have bc3 := bit 3 (by decide) (by decide)
  have ac4 := cap 4 (by decide) (by decide)
  have bc4 := bit 4 (by decide) (by decide)
  have ac5 := cap 5 (by decide) (by decide)
  have bc5 := bit 5 (by decide) (by decide)
  have hI : a 5 = 12 ∨ a 5 = 13 := by
    rcases hH with h5 | h7
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hJ : a 4 = 16 := by
    rcases hI with h12 | h13 <;> omega
  have hK : a 3 = 7 := by omega
  omega

private theorem short_2_numbers (a b : Nat → Nat)
    (cap : ∀ r, 2 ≤ r → r < 6 → a r ≤ 18)
    (bit : ∀ r, 2 ≤ r → r < 6 → b r ≤ 1)
    (_q2 : (a 2+b 2)/10 = 1)
    (_q3 : (a 3+b 3)/10 = 1)
    (_q4 : (a 4+b 4)/10 = 1)
    (_q5 : (a 5+b 5)/10 = 1)
    (_e2 : (a 2+0)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+1)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+0)%10+(a 5+b 5)%10 = a 6)
    (hH : a 6 = 5 ∨ a 6 = 7) : a 2 = 18 := by
  have ac2 := cap 2 (by decide) (by decide)
  have bc2 := bit 2 (by decide) (by decide)
  have ac3 := cap 3 (by decide) (by decide)
  have bc3 := bit 3 (by decide) (by decide)
  have ac4 := cap 4 (by decide) (by decide)
  have bc4 := bit 4 (by decide) (by decide)
  have ac5 := cap 5 (by decide) (by decide)
  have bc5 := bit 5 (by decide) (by decide)
  have hI : a 5 = 12 ∨ a 5 = 13 := by
    rcases hH with h5 | h7
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hJ : a 4 = 15 ∨ a 4 = 16 := by
    rcases hI with h12 | h13
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hK : a 3 = 17 := by
    rcases hJ with h15 | h16 <;> omega
  omega


private theorem short_1_impossible (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ShortOne s) (hb : a 10 = 0 ∨ a 10 = 11) : False := by
  rcases hp with ⟨pg,pd,l,k,j,i,tail⟩
  have hH := common_H_inputs s t a ht he tail hb
  have cap : ∀ r, 2 ≤ r → r < 6 → a r ≤ 18 :=
    fun r hlo hr => (ht r (by omega) (by omega)).1
  have bit : ∀ r, 2 ≤ r → r < 6 → (t r).high ≤ 1 :=
    fun r hlo hr => (ht r (by omega) (by omega)).2.2.1
  have q2 : (a 2+(t 2).high)/10 = 1 :=
    (ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2.1
  have em2 := emit_n (s 2) (t 2) (a 2) (a 3) 0
    (he 2 (by decide) (by decide)) l.1 l.2.1
  have q3 : (a 3+(t 3).high)/10 = 0 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have em3 := emit_n (s 3) (t 3) (a 3) (a 4) 1
    (he 3 (by decide) (by decide)) k.1 k.2.1
  have q4 : (a 4+(t 4).high)/10 = 1 :=
    (ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2.1
  have em4 := emit_n (s 4) (t 4) (a 4) (a 5) 0
    (he 4 (by decide) (by decide)) j.1 j.2.1
  have q5 : (a 5+(t 5).high)/10 = 1 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2.1
  have em5 := emit_n (s 5) (t 5) (a 5) (a 6) 0
    (he 5 (by decide) (by decide)) i.1 i.2.1
  have v2 := short_1_numbers a (fun r => (t r).high)
    cap bit q2 q3 q4 q5 em2 em3 em4 em5 hH
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using
      he 1 (by decide) (by decide)
  have hm := Nat.mod_lt (a 1+(s 1).low) (by decide : 0 < 10)
  omega

private theorem short_2_impossible (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ShortTwo s) (hb : a 10 = 0 ∨ a 10 = 11) : False := by
  rcases hp with ⟨pg,pd,l,k,j,i,tail⟩
  have hH := common_H_inputs s t a ht he tail hb
  have cap : ∀ r, 2 ≤ r → r < 6 → a r ≤ 18 :=
    fun r hlo hr => (ht r (by omega) (by omega)).1
  have bit : ∀ r, 2 ≤ r → r < 6 → (t r).high ≤ 1 :=
    fun r hlo hr => (ht r (by omega) (by omega)).2.2.1
  have q2 : (a 2+(t 2).high)/10 = 1 :=
    (ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2.1
  have em2 := emit_n (s 2) (t 2) (a 2) (a 3) 0
    (he 2 (by decide) (by decide)) l.1 l.2.1
  have q3 : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have em3 := emit_n (s 3) (t 3) (a 3) (a 4) 1
    (he 3 (by decide) (by decide)) k.1 k.2.1
  have q4 : (a 4+(t 4).high)/10 = 1 :=
    (ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2.1
  have em4 := emit_n (s 4) (t 4) (a 4) (a 5) 1
    (he 4 (by decide) (by decide)) j.1 j.2.1
  have q5 : (a 5+(t 5).high)/10 = 1 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2.1
  have em5 := emit_n (s 5) (t 5) (a 5) (a 6) 0
    (he 5 (by decide) (by decide)) i.1 i.2.1
  have v2 := short_2_numbers a (fun r => (t r).high)
    cap bit q2 q3 q4 q5 em2 em3 em4 em5 hH
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using
      he 1 (by decide) (by decide)
  have hm := Nat.mod_lt (a 1+(s 1).low) (by decide : 0 < 10)
  omega


private theorem long_numbers (a b : Nat → Nat)
    (cap : ∀ r, 2 ≤ r → r < 6 → a r ≤ 18)
    (bit : ∀ r, 2 ≤ r → r < 6 → b r ≤ 1)
    (_q2 : (a 2+b 2)/10 = 1)
    (_q3 : (a 3+b 3)/10 = 0)
    (_q4 : (a 4+b 4)/10 = 0)
    (_q5 : (a 5+b 5)/10 = 1)
    (_e2 : (a 2+0)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+1)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+1)%10+(a 5+b 5)%10 = a 6)
    (hH : a 6 = 5 ∨ a 6 = 7) :
    a 2 = 11 ∧ a 3 = 2 ∧ b 2 = 0 ∧ b 5 = 0 ∧
    ((a 4 = 5 ∧ a 5 = 12 ∧ b 3 = 0 ∧ b 4 = 1) ∨
     (a 4 = 6 ∧ a 5 = 13 ∧ b 3 = 1 ∧ b 4 = 0)) := by
  have bc2 := bit 2 (by decide) (by decide)
  have bc3 := bit 3 (by decide) (by decide)
  have bc4 := bit 4 (by decide) (by decide)
  have bc5 := bit 5 (by decide) (by decide)
  have n2 := scalar_n01 (a 2) (b 2) (a 3)
    (cap 2 (by decide) (by decide)) bc2 _q2 _e2
  have n3 := scalar_n10 (a 3) (b 3) (a 4) bc3 _q3 _e3
  have n4 := scalar_n10 (a 4) (b 4) (a 5) bc4 _q4 _e4
  have n5 := scalar_n11 (a 5) (b 5) (a 6)
    (cap 5 (by decide) (by decide)) bc5 _q5 _e5
  clear cap bit _q2 _q3 _q4 _q5 _e2 _e3 _e4 _e5
  rcases hH with h5 | h7
  · have v5 : a 5 = 12 := by omega
    have v4 : a 4 = 5 := by
      rcases n4 with exceptional | ordinary <;> omega
    have v3 : a 3 = 2 := by
      rcases n3 with exceptional | ordinary <;> omega
    have v2 : a 2 = 11 := by
      rcases n2 with exceptional | ordinary <;> omega
    exact ⟨v2,v3,by omega,by omega,
      Or.inl ⟨v4,v5,by omega,by omega⟩⟩
  · have v5 : a 5 = 13 := by omega
    have v4 : a 4 = 6 := by
      rcases n4 with exceptional | ordinary <;> omega
    have v3 : a 3 = 2 := by
      rcases n3 with exceptional | ordinary <;> omega
    have v2 : a 2 = 11 := by
      rcases n2 with exceptional | ordinary <;> omega
    exact ⟨v2,v3,by omega,by omega,
      Or.inr ⟨v4,v5,by omega,by omega⟩⟩

private theorem long_P_input (x b p lo d : Nat)
    (_hx : x ≤ 18) (_hb : b ≤ 1)
    (_hq : (x+b)/10 = p)
    (hp : (lo = 0 ∧ d = 3+p) ∨ (lo = 1 ∧ d = 2+p))
    (hem : (x+lo)%10+d = 11) :
    x = 8 ∨ x = 17 := by
  have ph : p = 0 ∨ p = 1 := by omega
  rcases hp with ⟨hl,hd⟩ | ⟨hl,hd⟩
  · rw [hl,hd] at hem
    rcases ph with p0 | p1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rw [hl,hd] at hem
    rcases ph with p0 | p1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)


private theorem long_after (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : LongAfter s) (hb : a 10 = 0 ∨ a 10 = 11) :
    FiveAfter t ∨ SevenAfter t := by
  rcases hp with ⟨pg,pform,l,k,j,i,tail⟩
  have hH := common_H_inputs s t a ht he tail hb
  have cap : ∀ r, 2 ≤ r → r < 6 → a r ≤ 18 :=
    fun r hlo hr => (ht r (by omega) (by omega)).1
  have bit : ∀ r, 2 ≤ r → r < 6 → (t r).high ≤ 1 :=
    fun r hlo hr => (ht r (by omega) (by omega)).2.2.1
  have q2 : (a 2+(t 2).high)/10 = 1 :=
    (ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2.1
  have em2 := emit_n (s 2) (t 2) (a 2) (a 3) 0
    (he 2 (by decide) (by decide)) l.1 l.2.1
  have q3 : (a 3+(t 3).high)/10 = 0 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have em3 := emit_n (s 3) (t 3) (a 3) (a 4) 1
    (he 3 (by decide) (by decide)) k.1 k.2.1
  have q4 : (a 4+(t 4).high)/10 = 0 :=
    (ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2.1
  have em4 := emit_n (s 4) (t 4) (a 4) (a 5) 1
    (he 4 (by decide) (by decide)) j.1 j.2.1
  have q5 : (a 5+(t 5).high)/10 = 1 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2.1
  have em5 := emit_n (s 5) (t 5) (a 5) (a 6) 1
    (he 5 (by decide) (by decide)) i.1 i.2.1
  obtain ⟨v2,v3,b2,b5,hcases⟩ := long_numbers a (fun r => (t r).high)
    cap bit q2 q3 q4 q5 em2 em3 em4 em5 hH
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using
      he 1 (by decide) (by decide)
  have v1 := long_P_input (a 1) (t 1).high (s 1).high
    (s 1).low (s 1).delay.toNat
    (ht 1 (by decide) (by decide)).1
    (ht 1 (by decide) (by decide)).2.2.1
    (ht 1 (by decide) (by decide)).2.2.2.1 pform
    (by simpa only [v2] using ep)
  have np := (next_overflow (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide))).trans pg
  have ndp := next_delay (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide)) pg
  have bp := (ht 1 (by decide) (by decide)).2.2.1
  have pd : 7 ≤ (t 1).delay.toNat := by
    rcases v1 with v8 | v17 <;> omega
  have n2 : Port (t 2) 0 1 0 0 :=
    next_nongrowth_port (s 2) (t 2) (a 2) 1 0
      (ht 2 (by decide) (by decide)) l.1
      (by simp only [v2,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) b2
  rcases hcases with ⟨v4,_v5,b3,b4⟩ | ⟨v4,_v5,b3,b4⟩
  · have n3 : Port (t 3) 0 0 0 0 :=
      next_nongrowth_port (s 3) (t 3) (a 3) 0 0
        (ht 3 (by decide) (by decide)) k.1
        (by simp only [v3,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) b3
    have n4 : Port (t 4) 0 0 1 0 :=
      next_nongrowth_port (s 4) (t 4) (a 4) 0 1
        (ht 4 (by decide) (by decide)) j.1
        (by simp only [v4,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) b4
    exact Or.inl ⟨np,pd,n2,n3,n4,b5⟩
  · have n3 : Port (t 3) 0 0 1 0 :=
      next_nongrowth_port (s 3) (t 3) (a 3) 0 1
        (ht 3 (by decide) (by decide)) k.1
        (by simp only [v3,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) b3
    have n4 : Port (t 4) 0 0 0 0 :=
      next_nongrowth_port (s 4) (t 4) (a 4) 0 0
        (ht 4 (by decide) (by decide)) j.1
        (by simp only [v4,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) b4
    exact Or.inr ⟨np,pd,n2,n3,n4,b5⟩


private theorem final_5_scalar (x y z w b2 b3 b4 b5 : Nat)
    (_hx : 7 ≤ x) (_hy : y ≤ 18)
    (_b2 : b2 ≤ 1) (_b3 : b3 ≤ 1) (_b4 : b4 ≤ 1) (_b5 : b5 ≤ 1)
    (_q2 : (x+b2)/10 = 0) (_q3 : (y+b3)/10 = 0)
    (_q4 : (z+b4)/10 = 1) (_q5 : (w+b5)/10 = 0)
    (_e2 : (x+1)%10+(x+b2)%10 = y)
    (_e3 : (y+0)%10+(y+b3)%10 = z)
    (_e4 : (z+0)%10+(z+b4)%10 = w) : False := by
  have vx : x = 9 := by omega
  have vy : y = 9 := by omega
  have vz : z = 18 := by omega
  omega

private theorem final_7_scalar (x y z w b2 b3 b4 b5 : Nat)
    (_hx : 7 ≤ x) (_hy : y ≤ 18)
    (_b2 : b2 ≤ 1) (_b3 : b3 ≤ 1) (_b4 : b4 ≤ 1) (_b5 : b5 ≤ 1)
    (_q2 : (x+b2)/10 = 0) (_q3 : (y+b3)/10 = 1)
    (_q4 : (z+b4)/10 = 0) (_q5 : (w+b5)/10 = 0)
    (_e2 : (x+1)%10+(x+b2)%10 = y)
    (_e3 : (y+0)%10+(y+b3)%10 = z)
    (_e4 : (z+0)%10+(z+b4)%10 = w) : False := by
  have vx : x = 9 := by
    by_cases h9 : x = 9
    · exact h9
    · have x8 : x ≤ 8 := by omega
      have y15 : 15 ≤ y := by omega
      have yq : y/10 = 1 := by omega
      omega
  have vy : y = 9 := by omega
  have vz : z = 9 := by omega
  omega


private theorem final_5_impossible (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : FiveAfter s) : False := by
  rcases hp with ⟨pg,pd,l,k,j,ih⟩
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using
      he 1 (by decide) (by decide)
  have a2lower : 7 ≤ a 2 := by omega
  have q2 : (a 2+(t 2).high)/10 = 0 :=
    (ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2.1
  have em2 := emit_n (s 2) (t 2) (a 2) (a 3) 1
    (he 2 (by decide) (by decide)) l.1 l.2.1
  have q3 : (a 3+(t 3).high)/10 = 0 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have em3 := emit_n (s 3) (t 3) (a 3) (a 4) 0
    (he 3 (by decide) (by decide)) k.1 k.2.1
  have q4 : (a 4+(t 4).high)/10 = 1 :=
    (ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2.1
  have em4 := emit_n (s 4) (t 4) (a 4) (a 5) 0
    (he 4 (by decide) (by decide)) j.1 j.2.1
  have q5 : (a 5+(t 5).high)/10 = 0 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans ih
  exact final_5_scalar (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high (t 5).high a2lower
    (ht 3 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1 q2 q3 q4 q5 em2 em3 em4

private theorem final_7_impossible (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : SevenAfter s) : False := by
  rcases hp with ⟨pg,pd,l,k,j,ih⟩
  have ep : (a 1+(s 1).low)%10+(s 1).delay.toNat = a 2 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using
      he 1 (by decide) (by decide)
  have a2lower : 7 ≤ a 2 := by omega
  have q2 : (a 2+(t 2).high)/10 = 0 :=
    (ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2.1
  have em2 := emit_n (s 2) (t 2) (a 2) (a 3) 1
    (he 2 (by decide) (by decide)) l.1 l.2.1
  have q3 : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have em3 := emit_n (s 3) (t 3) (a 3) (a 4) 0
    (he 3 (by decide) (by decide)) k.1 k.2.1
  have q4 : (a 4+(t 4).high)/10 = 0 :=
    (ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2.1
  have em4 := emit_n (s 4) (t 4) (a 4) (a 5) 0
    (he 4 (by decide) (by decide)) j.1 j.2.1
  have q5 : (a 5+(t 5).high)/10 = 0 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans ih
  exact final_7_scalar (a 2) (a 3) (a 4) (a 5)
    (t 2).high (t 3).high (t 4).high (t 5).high a2lower
    (ht 3 (by decide) (by decide)).1
    (ht 2 (by decide) (by decide)).2.2.1
    (ht 3 (by decide) (by decide)).2.2.1
    (ht 4 (by decide) (by decide)).2.2.1
    (ht 5 (by decide) (by decide)).2.2.1 q2 q3 q4 q5 em2 em3 em4


/-- Conditional obstruction for three consecutive original columns.
The first G input is14; only the first two D outputs are required binary.
No conclusion is asserted for the separate first-G9/H4 continuation. -/
theorem third_ports_low_H_fourteen_three_columns_impossible
    (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (ht : ∀ c, c < 3 → ∀ r, 1 ≤ r → r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (he : ∀ c, c < 3 → ∀ r, 1 ≤ r → r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (hp : ThirdPorts (s 0)) (hH : (s 0 6).high = 0)
    (hG : a 0 7 = 14)
    (hbinary : ∀ c, c < 2 → a c 10 = 0 ∨ a c 10 = 11) : False := by
  have hfirst := first_after (s 0) (s 1) (a 0)
    (ht 0 (by decide)) (he 0 (by decide)) hp hH hG (hbinary 0 (by decide))
  rcases hfirst with hshort | hshort | hlong
  · exact short_1_impossible (s 1) (s 2) (a 1)
      (ht 1 (by decide)) (he 1 (by decide)) hshort (hbinary 1 (by decide))
  · exact short_2_impossible (s 1) (s 2) (a 1)
      (ht 1 (by decide)) (he 1 (by decide)) hshort (hbinary 1 (by decide))
  · have hlast := long_after (s 1) (s 2) (a 1)
      (ht 1 (by decide)) (he 1 (by decide)) hlong (hbinary 1 (by decide))
    rcases hlast with hfive | hseven
    · exact final_5_impossible (s 2) (s 3) (a 2)
        (ht 2 (by decide)) (he 2 (by decide)) hfive
    · exact final_7_impossible (s 2) (s 3) (a 2)
        (ht 2 (by decide)) (he 2 (by decide)) hseven

#print axioms third_ports_low_H_fourteen_three_columns_impossible
end Direct196Overflow.AZeroLowGThirdFourteen
