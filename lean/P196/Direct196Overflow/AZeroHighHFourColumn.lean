import P196.Direct196Overflow.AZeroHighGBinaryTail

/-!
Four coherent P/L/K/J/I/H/G/F/E columns exclude the initial
H-high1/delay4 family. The same next states feed every following
column. No R state, complete centre, or graph membership is assumed.
-/
namespace Direct196Overflow.AZeroHighHFourColumn
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroHighGBinaryTail
set_option autoImplicit false
set_option Elab.async false

/-- The original growth schedule, in row order P,L,K,J,I,H,G,F,E. -/
def Growths (s : Nat → State) : Prop :=
  (s 0).overflow = 1 ∧ (s 1).overflow = 0 ∧ (s 2).overflow = 0 ∧
  (s 3).overflow = 0 ∧ (s 4).overflow = 0 ∧ (s 5).overflow = 1 ∧
  (s 6).overflow = 0 ∧ (s 7).overflow = 1 ∧ (s 8).overflow = 0

def PortPair (s : State) (l h : Nat) : Prop := s.low = l ∧ s.high = h
def GrowingPorts (s : State) (l h d : Nat) : Prop :=
  s.low = l ∧ s.high = h ∧ s.delay.toNat = d

def HighHFamily (s : Nat → State) : Prop :=
  Growths s ∧
  GrowingPorts (s 0) 1 0 1 ∧ PortPair (s 1) 1 1 ∧
  PortPair (s 2) 0 0 ∧ PortPair (s 3) 0 0 ∧ PortPair (s 4) 1 0 ∧
  GrowingPorts (s 5) 1 1 4 ∧ PortPair (s 6) 1 0 ∧
  GrowingPorts (s 7) 1 1 0 ∧ PortPair (s 8) 0 0

private def SixAfter (s : Nat → State) : Prop :=
  (s 5).delay.toNat ≤ 2 ∧ PortPair (s 6) 0 1 ∧
  ((s 7).low = 1 ∧ (s 7).delay.toNat = 4+(s 7).high) ∧
  PortPair (s 8) 0 1

private def NineAfter (s : Nat → State) : Prop :=
  8 ≤ (s 0).delay.toNat ∧ PortPair (s 1) 1 0 ∧
  PortPair (s 2) 0 1 ∧ PortPair (s 3) 0 0 ∧ PortPair (s 4) 0 1 ∧
  ((s 5).low = 1 ∧ 4 ≤ (s 5).delay.toNat) ∧ (s 6).high = 0

private def LowStrip (s : Nat → State) : Prop :=
  8 ≤ (s 0).delay.toNat ∧ PortPair (s 1) 1 0 ∧
  PortPair (s 2) 0 0 ∧ (s 3).high = 0

private def LiveAfter (s : Nat → State) : Prop :=
  ∃ b, b ≤ 1 ∧ GrowingPorts (s 0) 0 b (8+b) ∧
  PortPair (s 1) 1 1 ∧ PortPair (s 2) 0 0 ∧ PortPair (s 3) 0 1 ∧
  PortPair (s 4) 1 0 ∧ GrowingPorts (s 5) 1 1 0 ∧
  PortPair (s 6) 0 0 ∧ GrowingPorts (s 7) 1 1 0 ∧ PortPair (s 8) 0 0

private def SevenAfter (s : Nat → State) : Prop :=
  (s 0).delay.toNat ≤ 5 ∧ PortPair (s 1) 1 1 ∧
  PortPair (s 2) 0 1 ∧ PortPair (s 3) 1 1 ∧ PortPair (s 4) 0 1 ∧
  ((s 5).low = 1 ∧ (s 5).delay.toNat = 6+(s 5).high) ∧
  PortPair (s 6) 0 0 ∧
  ((s 7).low = 1 ∧ (s 7).delay.toNat = 4+(s 7).high) ∧ PortPair (s 8) 0 1

private def FourAfter (s : Nat → State) : Prop :=
  (((s 0).low = 0 ∧ (s 0).delay.toNat = 4+(s 0).high) ∨
   ((s 0).low = 1 ∧ (s 0).delay.toNat = 3+(s 0).high)) ∧
  PortPair (s 1) 1 1 ∧ PortPair (s 2) 0 1 ∧ PortPair (s 3) 1 0 ∧
  PortPair (s 4) 0 0 ∧
  ((s 5).low = 1 ∧ (s 5).delay.toNat = 3+(s 5).high) ∧
  PortPair (s 6) 0 1 ∧ GrowingPorts (s 7) 1 1 0 ∧ PortPair (s 8) 0 0

private def FinalStrip (s : Nat → State) : Prop :=
  (s 0).delay.toNat = 0 ∧ PortPair (s 1) 1 1 ∧
  PortPair (s 2) 1 0 ∧ (s 3).high = 1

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

private theorem emit_n (s t : State) (q z l : Nat)
    (he : emit s q t.high = z) (hg : s.overflow = 0) (hl : s.low = l) :
    (q+l)%10+(q+t.high)%10 = z := by
  simpa only [emit,hg,if_true,hl] using he

private theorem emit_o (s t : State) (q z l d : Nat)
    (he : emit s q t.high = z) (hg : s.overflow = 1)
    (hl : s.low = l) (hd : s.delay.toNat = d) :
    (q+l)%10+d = z := by
  simpa only [emit,hg,Nat.one_ne_zero,if_false,hl,hd] using he

private theorem growth_next (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (hg : Growths s) : Growths t := by
  rcases hg with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
  exact ⟨(next_overflow _ _ _ (ht 0 (by decide))).trans g0,
    (next_overflow _ _ _ (ht 1 (by decide))).trans g1,
    (next_overflow _ _ _ (ht 2 (by decide))).trans g2,
    (next_overflow _ _ _ (ht 3 (by decide))).trans g3,
    (next_overflow _ _ _ (ht 4 (by decide))).trans g4,
    (next_overflow _ _ _ (ht 5 (by decide))).trans g5,
    (next_overflow _ _ _ (ht 6 (by decide))).trans g6,
    (next_overflow _ _ _ (ht 7 (by decide))).trans g7,
    (next_overflow _ _ _ (ht 8 (by decide))).trans g8⟩

private theorem zero_high_zero_emit (q b z : Nat)
    (_hq : (q+b)/10 = 0)
    (he : (q+0)%10+(q+b)%10 = z) : 2*q+b = z := by
  have hqb : q+b < 10 := by omega
  have hq : q < 10 := by omega
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hqb] at he
  omega

private theorem zero_high_one_emit (q b z : Nat)
    (_hq : (q+b)/10 = 0)
    (he : (q+1)%10+(q+b)%10 = z) :
    (q ≤ 8 ∧ 2*q+1+b = z) ∨ (q = 9 ∧ b = 0 ∧ z = 9) := by
  have hqb : q+b < 10 := by omega
  have hc : q ≤ 8 ∨ q = 9 := by omega
  rcases hc with hsmall | hnine
  · have hlow : q+1 < 10 := by omega
    simp only [Nat.mod_eq_of_lt hlow, Nat.mod_eq_of_lt hqb] at he
    exact Or.inl ⟨hsmall, by omega⟩
  · have hb : b = 0 := by omega
    have hz : z = 9 := by simpa [hnine, hb] using he.symm
    exact Or.inr ⟨hnine, hb, hz⟩

private theorem one_high_zero_emit (q b z : Nat)
    (_cap : q ≤ 18) (_bit : b ≤ 1) (_hq : (q+b)/10 = 1)
    (he : (q+0)%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 1 ∧ z = 9) ∨ (10 ≤ q ∧ 2*q+b = z+20) := by
  have hc : q = 9 ∨ 10 ≤ q := by omega
  rcases hc with hnine | hlarge
  · have hb : b = 1 := by omega
    have hz : z = 9 := by simpa [hnine, hb] using he.symm
    exact Or.inl ⟨hnine, hb, hz⟩
  · have hlow : q/10 = 1 := by omega
    have hm0 := Nat.mod_add_div q 10
    have hm1 := Nat.mod_add_div (q+b) 10
    rw [hlow] at hm0
    rw [_hq] at hm1
    simp only [Nat.add_zero] at he
    exact Or.inr ⟨hlarge, by omega⟩

private theorem one_high_one_emit (q b z : Nat)
    (_cap : q ≤ 18) (_bit : b ≤ 1) (_hq : (q+b)/10 = 1)
    (he : (q+1)%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 1 ∧ z = 0) ∨ (10 ≤ q ∧ 2*q+1+b = z+20) := by
  have hc : q = 9 ∨ 10 ≤ q := by omega
  rcases hc with hnine | hlarge
  · have hb : b = 1 := by omega
    have hz : z = 0 := by simpa [hnine, hb] using he.symm
    exact Or.inl ⟨hnine, hb, hz⟩
  · have hlow : (q+1)/10 = 1 := by omega
    have hm0 := Nat.mod_add_div (q+1) 10
    have hm1 := Nat.mod_add_div (q+b) 10
    rw [hlow] at hm0
    rw [_hq] at hm1
    exact Or.inr ⟨hlarge, by omega⟩

private theorem one_high_overflow_one_emit (q b d z : Nat)
    (_cap : q ≤ 18) (_bit : b ≤ 1) (_hq : (q+b)/10 = 1)
    (_he : (q+1)%10+d = z) : q+1+d = z+10 := by
  have hlow : (q+1)/10 = 1 := by omega
  have hm := Nat.mod_add_div (q+1) 10
  rw [hlow] at hm
  omega

private theorem zero_high_overflow_one_emit (q b d z : Nat)
    (_hq : (q+b)/10 = 0) (he : (q+1)%10+d = z) :
    (q ≤ 8 ∧ q+1+d = z) ∨ (q = 9 ∧ b = 0 ∧ d = z) := by
  have hqb : q+b < 10 := by omega
  have hc : q ≤ 8 ∨ q = 9 := by omega
  rcases hc with hsmall | hnine
  · have hlow : q+1 < 10 := by omega
    rw [Nat.mod_eq_of_lt hlow] at he
    exact Or.inl ⟨hsmall, he⟩
  · have hb : b = 0 := by omega
    have hz : d = z := by simpa [hnine] using he
    exact Or.inr ⟨hnine, hb, hz⟩

private def FirstNumbers (a b : Nat → Nat) : Prop :=
  (a 0 = 8 ∧ a 1 = 10 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 5 ∧ a 5 = 11 ∧ a 6 = 6 ∧ a 7 = 14 ∧ a 8 = 5 ∧ b 1 = 0 ∧ b 2 = 0 ∧ b 3 = 1 ∧ b 4 = 0 ∧ b 6 = 1 ∧ b 8 = 1) ∨
  (a 0 = 8 ∧ a 1 = 10 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 6 ∧ a 5 = 14 ∧ a 6 = 9 ∧ a 7 = 9 ∧ a 8 = 0 ∧ b 1 = 0 ∧ b 2 = 1 ∧ b 3 = 0 ∧ b 4 = 1 ∧ b 6 = 0 ∧ b 7 = 1 ∧ b 8 = 0) ∨
  (a 0 = 8 ∧ a 1 = 10 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 4 ∧ a 5 = 9 ∧ a 6 = 4 ∧ a 7 = 9 ∧ a 8 = 0 ∧ b 1 = 0 ∧ b 2 = 0 ∧ b 3 = 0 ∧ b 4 = 0 ∧ b 5 = 1 ∧ b 6 = 0 ∧ b 7 = 1 ∧ b 8 = 0) ∨
  (a 0 = 8 ∧ a 1 = 10 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 9 ∧ a 5 = 9 ∧ a 6 = 4 ∧ a 7 = 9 ∧ a 8 = 0 ∧ b 1 = 1 ∧ b 2 = 0 ∧ b 3 = 1 ∧ b 4 = 0 ∧ b 5 = 1 ∧ b 6 = 0 ∧ b 7 = 1 ∧ b 8 = 0)

private theorem first_numbers (a b : Nat → Nat)
    (cap : ∀ r, r < 9 → a r ≤ 18) (bit : ∀ r, r < 9 → b r ≤ 1)
    (_q0 : (a 0+b 0)/10 = 0)
    (_q1 : (a 1+b 1)/10 = 1)
    (_q2 : (a 2+b 2)/10 = 0)
    (_q3 : (a 3+b 3)/10 = 0)
    (_q4 : (a 4+b 4)/10 = 0)
    (_q5 : (a 5+b 5)/10 = 1)
    (_q6 : (a 6+b 6)/10 = 0)
    (_q7 : (a 7+b 7)/10 = 1)
    (_q8 : (a 8+b 8)/10 = 0)
    (_e0 : (a 0+1)%10+1 = a 1)
    (_e1 : (a 1+1)%10+(a 1+b 1)%10 = a 2)
    (_e2 : (a 2+0)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+0)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+1)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+1)%10+4 = a 6)
    (_e6 : (a 6+1)%10+(a 6+b 6)%10 = a 7)
    (_e7 : (a 7+1)%10+0 = a 8)
    (_e8 : (a 8+0)%10+(a 8+b 8)%10 = a 9)
    (hd : a 9 = 0 ∨ a 9 = 11) : FirstNumbers a b := by
  have ac0 := cap 0 (by decide)
  have ac1 := cap 1 (by decide)
  have ac2 := cap 2 (by decide)
  have ac3 := cap 3 (by decide)
  have ac4 := cap 4 (by decide)
  have ac5 := cap 5 (by decide)
  have ac6 := cap 6 (by decide)
  have ac7 := cap 7 (by decide)
  have ac8 := cap 8 (by decide)
  have bc0 := bit 0 (by decide)
  have bc1 := bit 1 (by decide)
  have bc2 := bit 2 (by decide)
  have bc3 := bit 3 (by decide)
  have bc4 := bit 4 (by decide)
  have bc5 := bit 5 (by decide)
  have bc6 := bit 6 (by decide)
  have bc7 := bit 7 (by decide)
  have bc8 := bit 8 (by decide)
  have z0 := zero_high_overflow_one_emit (a 0) (b 0) 1 (a 1) _q0 _e0
  have z1 := one_high_one_emit (a 1) (b 1) (a 2) ac1 bc1 _q1 _e1
  have z2 := zero_high_zero_emit (a 2) (b 2) (a 3) _q2 _e2
  have z3 := zero_high_zero_emit (a 3) (b 3) (a 4) _q3 _e3
  have z4 := zero_high_one_emit (a 4) (b 4) (a 5) _q4 _e4
  have z5 := one_high_overflow_one_emit (a 5) (b 5) 4 (a 6) ac5 bc5 _q5 _e5
  have z6 := zero_high_one_emit (a 6) (b 6) (a 7) _q6 _e6
  have z7 := one_high_overflow_one_emit (a 7) (b 7) 0 (a 8) ac7 bc7 _q7 _e7
  have z8 := zero_high_zero_emit (a 8) (b 8) (a 9) _q8 _e8
  have qb5 : 10 ≤ a 5+b 5 := by omega
  have qb7 : 10 ≤ a 7+b 7 := by omega
  clear cap bit _q0 _q1 _q2 _q3 _q4 _q5 _q6 _q7 _q8
    _e0 _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8
  have hE : (a 8 = 0 ∧ b 8 = 0) ∨ (a 8 = 5 ∧ b 8 = 1) := by
    rcases hd with hd | hd <;> omega
  have hG : a 6 = 4 ∨ a 6 = 6 ∨ a 6 = 9 := by
    rcases hE with hE | hE <;> rcases z6 with z6 | z6 <;> omega
  unfold FirstNumbers
  rcases hG with h4 | h6 | h9
  · have hH : a 5 = 9 := by omega
    have hI : (a 4 = 4 ∧ b 4 = 0) ∨ (a 4 = 9 ∧ b 4 = 0) := by
      rcases z4 with z4 | z4 <;> omega
    have htail : a 7 = 9 ∧ a 8 = 0 ∧ b 5 = 1 ∧
        b 6 = 0 ∧ b 7 = 1 ∧ b 8 = 0 := by
      rcases z6 with z6 | z6 <;> omega
    rcases htail with ⟨v7,v8,hb5,hb6,hb7,hb8⟩
    rcases hI with ⟨hI4,hb4⟩ | ⟨hI9,hb4⟩
    · have hJ : a 3 = 2 ∧ b 3 = 0 := by omega
      have hK : a 2 = 1 ∧ b 2 = 0 := by omega
      have hL : a 1 = 10 ∧ b 1 = 0 := by
        rcases z1 with z1 | z1 <;> omega
      have hP : a 0 = 8 := by rcases z0 with z0 | z0 <;> omega
      exact Or.inr (Or.inr (Or.inl
        ⟨hP,hL.1,hK.1,hJ.1,hI4,hH,h4,v7,v8,hL.2,hK.2,hJ.2,hb4,hb5,hb6,hb7,hb8⟩))
    · have hJ : a 3 = 4 ∧ b 3 = 1 := by omega
      have hK : a 2 = 2 ∧ b 2 = 0 := by omega
      have hL : a 1 = 10 ∧ b 1 = 1 := by
        rcases z1 with z1 | z1 <;> omega
      have hP : a 0 = 8 := by rcases z0 with z0 | z0 <;> omega
      exact Or.inr (Or.inr (Or.inr
        ⟨hP,hL.1,hK.1,hJ.1,hI9,hH,h4,v7,v8,hL.2,hK.2,hJ.2,hb4,hb5,hb6,hb7,hb8⟩))
  · have hH : a 5 = 11 := by omega
    have hI : a 4 = 5 ∧ b 4 = 0 := by
      rcases z4 with z4 | z4 <;> omega
    have hJ : a 3 = 2 ∧ b 3 = 1 := by omega
    have hK : a 2 = 1 ∧ b 2 = 0 := by omega
    have hL : a 1 = 10 ∧ b 1 = 0 := by
      rcases z1 with z1 | z1 <;> omega
    have hP : a 0 = 8 := by rcases z0 with z0 | z0 <;> omega
    have htail : a 7 = 14 ∧ a 8 = 5 ∧ b 6 = 1 ∧ b 8 = 1 := by
      rcases z6 with z6 | z6 <;> omega
    rcases htail with ⟨v7,v8,hb6,hb8⟩
    exact Or.inl ⟨hP,hL.1,hK.1,hJ.1,hI.1,hH,h6,v7,v8,hL.2,hK.2,hJ.2,hI.2,hb6,hb8⟩
  · have hH : a 5 = 14 := by omega
    have hI : a 4 = 6 ∧ b 4 = 1 := by
      rcases z4 with z4 | z4 <;> omega
    have hJ : a 3 = 3 ∧ b 3 = 0 := by omega
    have hK : a 2 = 1 ∧ b 2 = 1 := by omega
    have hL : a 1 = 10 ∧ b 1 = 0 := by
      rcases z1 with z1 | z1 <;> omega
    have hP : a 0 = 8 := by rcases z0 with z0 | z0 <;> omega
    have htail : a 7 = 9 ∧ a 8 = 0 ∧ b 6 = 0 ∧ b 7 = 1 ∧ b 8 = 0 := by
      rcases z6 with z6 | z6 <;> omega
    rcases htail with ⟨v7,v8,hb6,hb7,hb8⟩
    exact Or.inr (Or.inl
      ⟨hP,hL.1,hK.1,hJ.1,hI.1,hH,h9,v7,v8,hL.2,hK.2,hJ.2,hI.2,hb6,hb7,hb8⟩)

private theorem first_after (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hf : HighHFamily s) (hd : a 9 = 0 ∨ a 9 = 11) :
    SixAfter t ∨ NineAfter t ∨ LowStrip t ∨ LiveAfter t := by
  rcases hf with ⟨hg,p,l,k,j,i,h,g,f,e⟩
  rcases hg with ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8⟩
  have cap : ∀ r, r < 9 → a r ≤ 18 := fun r hr => (ht r hr).1
  have bit : ∀ r, r < 9 → (t r).high ≤ 1 := fun r hr => (ht r hr).2.2.1
  have q0 : (a 0+(t 0).high)/10 = 0 :=
    (ht 0 (by decide)).2.2.2.1.trans p.2.1
  have em0 : (a 0+1)%10+1 = a 1 :=
    emit_o (s 0) (t 0) (a 0) (a 1) 1 (1)
      (he 0 (by decide)) o0 p.1 p.2.2
  have q1 : (a 1+(t 1).high)/10 = 1 :=
    (ht 1 (by decide)).2.2.2.1.trans l.2
  have em1 : (a 1+1)%10+(a 1+(t 1).high)%10 = a 2 :=
    emit_n (s 1) (t 1) (a 1) (a 2) 1
      (he 1 (by decide)) o1 l.1
  have q2 : (a 2+(t 2).high)/10 = 0 :=
    (ht 2 (by decide)).2.2.2.1.trans k.2
  have em2 : (a 2+0)%10+(a 2+(t 2).high)%10 = a 3 :=
    emit_n (s 2) (t 2) (a 2) (a 3) 0
      (he 2 (by decide)) o2 k.1
  have q3 : (a 3+(t 3).high)/10 = 0 :=
    (ht 3 (by decide)).2.2.2.1.trans j.2
  have em3 : (a 3+0)%10+(a 3+(t 3).high)%10 = a 4 :=
    emit_n (s 3) (t 3) (a 3) (a 4) 0
      (he 3 (by decide)) o3 j.1
  have q4 : (a 4+(t 4).high)/10 = 0 :=
    (ht 4 (by decide)).2.2.2.1.trans i.2
  have em4 : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 :=
    emit_n (s 4) (t 4) (a 4) (a 5) 1
      (he 4 (by decide)) o4 i.1
  have q5 : (a 5+(t 5).high)/10 = 1 :=
    (ht 5 (by decide)).2.2.2.1.trans h.2.1
  have em5 : (a 5+1)%10+4 = a 6 :=
    emit_o (s 5) (t 5) (a 5) (a 6) 1 (4)
      (he 5 (by decide)) o5 h.1 h.2.2
  have q6 : (a 6+(t 6).high)/10 = 0 :=
    (ht 6 (by decide)).2.2.2.1.trans g.2
  have em6 : (a 6+1)%10+(a 6+(t 6).high)%10 = a 7 :=
    emit_n (s 6) (t 6) (a 6) (a 7) 1
      (he 6 (by decide)) o6 g.1
  have q7 : (a 7+(t 7).high)/10 = 1 :=
    (ht 7 (by decide)).2.2.2.1.trans f.2.1
  have em7 : (a 7+1)%10+0 = a 8 :=
    emit_o (s 7) (t 7) (a 7) (a 8) 1 (0)
      (he 7 (by decide)) o7 f.1 f.2.2
  have q8 : (a 8+(t 8).high)/10 = 0 :=
    (ht 8 (by decide)).2.2.2.1.trans e.2
  have em8 : (a 8+0)%10+(a 8+(t 8).high)%10 = a 9 :=
    emit_n (s 8) (t 8) (a 8) (a 9) 0
      (he 8 (by decide)) o8 e.1
  have hn := first_numbers a (fun r => (t r).high) cap bit
    q0 q1 q2 q3 q4 q5 q6 q7 q8 em0 em1 em2 em3 em4 em5 em6 em7 em8 hd
  have nl0 : (t 0).low = (a 0+1)/10 := by
    simpa only [p.1] using next_low (s 0) (t 0) (a 0) (ht 0 (by decide))
  have nl1 : (t 1).low = (a 1+1)/10 := by
    simpa only [l.1] using next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
  have nl2 : (t 2).low = (a 2+0)/10 := by
    simpa only [k.1] using next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
  have nl3 : (t 3).low = (a 3+0)/10 := by
    simpa only [j.1] using next_low (s 3) (t 3) (a 3) (ht 3 (by decide))
  have nl4 : (t 4).low = (a 4+1)/10 := by
    simpa only [i.1] using next_low (s 4) (t 4) (a 4) (ht 4 (by decide))
  have nl5 : (t 5).low = (a 5+1)/10 := by
    simpa only [h.1] using next_low (s 5) (t 5) (a 5) (ht 5 (by decide))
  have nl6 : (t 6).low = (a 6+1)/10 := by
    simpa only [g.1] using next_low (s 6) (t 6) (a 6) (ht 6 (by decide))
  have nl7 : (t 7).low = (a 7+1)/10 := by
    simpa only [f.1] using next_low (s 7) (t 7) (a 7) (ht 7 (by decide))
  have nl8 : (t 8).low = (a 8+0)/10 := by
    simpa only [e.1] using next_low (s 8) (t 8) (a 8) (ht 8 (by decide))
  have nd0 := next_delay (s 0) (t 0) (a 0) (ht 0 (by decide)) o0
  have nd5 := next_delay (s 5) (t 5) (a 5) (ht 5 (by decide)) o5
  have nd7 := next_delay (s 7) (t 7) (a 7) (ht 7 (by decide)) o7
  have nb0 := bit 0 (by decide)
  have nb1 := bit 1 (by decide)
  have nb2 := bit 2 (by decide)
  have nb3 := bit 3 (by decide)
  have nb4 := bit 4 (by decide)
  have nb5 := bit 5 (by decide)
  have nb6 := bit 6 (by decide)
  have nb7 := bit 7 (by decide)
  have nb8 := bit 8 (by decide)
  rcases hn with h0 | h1 | h2 | h3
  · rcases h0 with ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,b1,b2,b3,b4,b6,b8⟩
    apply Or.inl
    simp only [SixAfter,PortPair]
    omega
  · rcases h1 with ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,b1,b2,b3,b4,b6,b7,b8⟩
    refine Or.inr (Or.inl ?_)
    simp only [NineAfter,PortPair]
    omega
  · rcases h2 with ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,b1,b2,b3,b4,b5,b6,b7,b8⟩
    refine Or.inr (Or.inr (Or.inl ?_))
    simp only [LowStrip,PortPair]
    omega
  · rcases h3 with ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,b1,b2,b3,b4,b5,b6,b7,b8⟩
    change (t 1).high = 1 at b1
    change (t 2).high = 0 at b2
    change (t 3).high = 1 at b3
    change (t 4).high = 0 at b4
    change (t 5).high = 1 at b5
    change (t 6).high = 0 at b6
    change (t 7).high = 1 at b7
    change (t 8).high = 0 at b8
    have hd0 : (t 0).delay.toNat = 8+(t 0).high := by
      have hr : 8+(t 0).high < 10 := by omega
      simpa only [v0,Nat.mod_eq_of_lt hr] using nd0
    have hd5 : (t 5).delay.toNat = 0 := by simpa [v5,b5] using nd5
    have hd7 : (t 7).delay.toNat = 0 := by simpa [v7,b7] using nd7
    refine Or.inr (Or.inr (Or.inr ?_))
    refine ⟨(t 0).high,nb0,⟨?_,rfl,hd0⟩,⟨?_,b1⟩,
      ⟨?_,b2⟩,⟨?_,b3⟩,⟨?_,b4⟩,⟨?_,b5,hd5⟩,
      ⟨?_,b6⟩,⟨?_,b7,hd7⟩,⟨?_,b8⟩⟩
    · simpa only [v0,Nat.reduceAdd,Nat.reduceDiv] using nl0
    · simpa only [v1,Nat.reduceAdd,Nat.reduceDiv] using nl1
    · simpa only [v2,Nat.reduceAdd,Nat.reduceDiv] using nl2
    · simpa only [v3,Nat.reduceAdd,Nat.reduceDiv] using nl3
    · simpa only [v4,Nat.reduceAdd,Nat.reduceDiv] using nl4
    · simpa only [v5,Nat.reduceAdd,Nat.reduceDiv] using nl5
    · simpa only [v6,Nat.reduceAdd,Nat.reduceDiv] using nl6
    · simpa only [v7,Nat.reduceAdd,Nat.reduceDiv] using nl7
    · simpa only [v8,Nat.reduceAdd,Nat.reduceDiv] using nl8

private theorem six_after_impossible (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hg : Growths s) (hf : SixAfter s) (hd : a 9 = 0 ∨ a 9 = 11) : False := by
  rcases hg with ⟨_o0,_o1,_o2,_o3,_o4,o5,o6,o7,o8⟩
  rcases hf with ⟨hh,g,f,e⟩
  apply small_delay_binary_tail_impossible
    (fun r => s (r+5)) (fun r => t (r+5)) (fun r => a (r+5))
    (fun r hr => ht (r+5) (by omega))
    (fun r hr => he (r+5) (by omega))
    o5 hh ⟨o6,g.1,g.2⟩ ⟨o7,f.1,f.2⟩ ⟨o8,e.1,e.2⟩ hd

private theorem low_strip_impossible (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hg : Growths s) (hf : LowStrip s) : False := by
  rcases hg with ⟨o0,o1,o2,_o3,_o4,_o5,_o6,_o7,_o8⟩
  rcases hf with ⟨pd,l,k,j⟩
  have ep : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,o0,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have hL : 8 ≤ a 1 := by omega
  have b1 := (ht 1 (by decide)).2.2.1
  have b2 := (ht 2 (by decide)).2.2.1
  have b3 := (ht 3 (by decide)).2.2.1
  have q1 := (ht 1 (by decide)).2.2.2.1.trans l.2
  have q2 := (ht 2 (by decide)).2.2.2.1.trans k.2
  have q3 := (ht 3 (by decide)).2.2.2.1.trans j
  have e1 := emit_n (s 1) (t 1) (a 1) (a 2) 1 (he 1 (by decide)) o1 l.1
  have e2 := emit_n (s 2) (t 2) (a 2) (a 3) 0 (he 2 (by decide)) o2 k.1
  omega

private theorem final_strip_impossible (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hg : Growths s) (hf : FinalStrip s) : False := by
  rcases hg with ⟨o0,o1,o2,_o3,_o4,_o5,_o6,_o7,_o8⟩
  rcases hf with ⟨pd,l,k,j⟩
  have ep : (a 0+(s 0).low)%10 = a 1 := by
    simpa only [emit,o0,Nat.one_ne_zero,if_false,pd,Nat.add_zero]
      using he 0 (by decide)
  have hm := Nat.mod_lt (a 0+(s 0).low) (by decide : 0 < 10)
  have b1 := (ht 1 (by decide)).2.2.1
  have b2 := (ht 2 (by decide)).2.2.1
  have b3 := (ht 3 (by decide)).2.2.1
  have q1 := (ht 1 (by decide)).2.2.2.1.trans l.2
  have q2 := (ht 2 (by decide)).2.2.2.1.trans k.2
  have q3 := (ht 3 (by decide)).2.2.2.1.trans j
  have e1 := emit_n (s 1) (t 1) (a 1) (a 2) 1 (he 1 (by decide)) o1 l.1
  have e2 := emit_n (s 2) (t 2) (a 2) (a 3) 1 (he 2 (by decide)) o2 k.1
  have hL : a 1 = 9 := by omega
  have hK : a 2 = 0 := by omega
  have hJ : a 3 ≤ 2 := by omega
  omega

private theorem nine_after_impossible (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hg : Growths s) (hf : NineAfter s) : False := by
  rcases hg with ⟨o0,o1,o2,o3,o4,o5,_o6,_o7,_o8⟩
  rcases hf with ⟨pd,l,k,j,i,h,g⟩
  have ep : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,o0,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have hL : 8 ≤ a 1 := by omega
  have b1 := (ht 1 (by decide)).2.2.1
  have b2 := (ht 2 (by decide)).2.2.1
  have b3 := (ht 3 (by decide)).2.2.1
  have b4 := (ht 4 (by decide)).2.2.1
  have b6 := (ht 6 (by decide)).2.2.1
  have q1 := (ht 1 (by decide)).2.2.2.1.trans l.2
  have q2 := (ht 2 (by decide)).2.2.2.1.trans k.2
  have q3 := (ht 3 (by decide)).2.2.2.1.trans j.2
  have q4 := (ht 4 (by decide)).2.2.2.1.trans i.2
  have q6 := (ht 6 (by decide)).2.2.2.1.trans g
  have e1 := emit_n (s 1) (t 1) (a 1) (a 2) 1 (he 1 (by decide)) o1 l.1
  have e2 := emit_n (s 2) (t 2) (a 2) (a 3) 0 (he 2 (by decide)) o2 k.1
  have e3 := emit_n (s 3) (t 3) (a 3) (a 4) 0 (he 3 (by decide)) o3 j.1
  have e4 := emit_n (s 4) (t 4) (a 4) (a 5) 0 (he 4 (by decide)) o4 i.1
  have e5 := emit_o (s 5) (t 5) (a 5) (a 6) 1 ((s 5).delay.toNat)
    (he 5 (by decide)) o5 h.1 rfl
  have hD : 4 ≤ (s 5).delay.toNat := h.2
  have hcases : a 1 = 8 ∨ a 1 = 9 := by omega
  rcases hcases with h8 | h9
  · have z1 := zero_high_one_emit (a 1) (t 1).high (a 2) q1 e1
    have hK : 17 ≤ a 2 := by rcases z1 with z1 | z1 <;> omega
    have z2 := one_high_zero_emit (a 2) (t 2).high (a 3)
      (ht 2 (by decide)).1 b2 q2 e2
    have hJ : 14 ≤ a 3 := by rcases z2 with z2 | z2 <;> omega
    omega
  · have hK : a 2 = 9 := by omega
    have hJ : a 3 = 9 := by omega
    have hI : a 4 = 18 := by omega
    have hH : a 5 = 16 ∨ a 5 = 17 := by omega
    rcases hH with h16 | h17 <;> omega

private def SecondNumbers (a b : Nat → Nat) (beta : Nat) : Prop :=
  ((a 0 = 4 ∧ beta = 0) ∨ (a 0 = 13 ∧ beta = 1)) ∧
  a 1 = 12 ∧ a 2 = 6 ∧ a 3 = 13 ∧ b 1 = 1 ∧ b 2 = 1 ∧
  ((a 4 = 6 ∧ a 5 = 13 ∧ a 6 = 4 ∧ a 7 = 9 ∧ a 8 = 0 ∧
      b 3 = 0 ∧ b 4 = 0 ∧ b 6 = 1 ∧ b 7 = 1 ∧ b 8 = 0) ∨
   (a 4 = 7 ∧ a 5 = 16 ∧ a 6 = 7 ∧ a 7 = 14 ∧ a 8 = 5 ∧
      b 3 = 1 ∧ b 4 = 1 ∧ b 6 = 0 ∧ b 8 = 1))

private theorem second_numbers (a b : Nat → Nat) (beta : Nat)
    (cap : ∀ r, r < 9 → a r ≤ 18) (bit : ∀ r, r < 9 → b r ≤ 1)
    (_hbeta : beta ≤ 1)
    (_q0 : (a 0+b 0)/10 = beta)
    (_q1 : (a 1+b 1)/10 = 1)
    (_q2 : (a 2+b 2)/10 = 0)
    (_q3 : (a 3+b 3)/10 = 1)
    (_q4 : (a 4+b 4)/10 = 0)
    (_q5 : (a 5+b 5)/10 = 1)
    (_q6 : (a 6+b 6)/10 = 0)
    (_q7 : (a 7+b 7)/10 = 1)
    (_q8 : (a 8+b 8)/10 = 0)
    (_e0 : (a 0+0)%10+(8+beta) = a 1)
    (_e1 : (a 1+1)%10+(a 1+b 1)%10 = a 2)
    (_e2 : (a 2+0)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+0)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+1)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+1)%10+(0) = a 6)
    (_e6 : (a 6+0)%10+(a 6+b 6)%10 = a 7)
    (_e7 : (a 7+1)%10+(0) = a 8)
    (_e8 : (a 8+0)%10+(a 8+b 8)%10 = a 9)
    (hd : a 9 = 0 ∨ a 9 = 11) : SecondNumbers a b beta := by
  have ac0 := cap 0 (by decide)
  have ac1 := cap 1 (by decide)
  have ac2 := cap 2 (by decide)
  have ac3 := cap 3 (by decide)
  have ac4 := cap 4 (by decide)
  have ac5 := cap 5 (by decide)
  have ac6 := cap 6 (by decide)
  have ac7 := cap 7 (by decide)
  have ac8 := cap 8 (by decide)
  have bc0 := bit 0 (by decide)
  have bc1 := bit 1 (by decide)
  have bc2 := bit 2 (by decide)
  have bc3 := bit 3 (by decide)
  have bc4 := bit 4 (by decide)
  have bc5 := bit 5 (by decide)
  have bc6 := bit 6 (by decide)
  have bc7 := bit 7 (by decide)
  have bc8 := bit 8 (by decide)
  have z1 := one_high_one_emit (a 1) (b 1) (a 2) ac1 bc1 _q1 _e1
  have z2 := zero_high_zero_emit (a 2) (b 2) (a 3) _q2 _e2
  have z3 := one_high_zero_emit (a 3) (b 3) (a 4) ac3 bc3 _q3 _e3
  have z4 := zero_high_one_emit (a 4) (b 4) (a 5) _q4 _e4
  have z5 := one_high_overflow_one_emit (a 5) (b 5) 0 (a 6) ac5 bc5 _q5 _e5
  have z6 := zero_high_zero_emit (a 6) (b 6) (a 7) _q6 _e6
  have z7 := one_high_overflow_one_emit (a 7) (b 7) 0 (a 8) ac7 bc7 _q7 _e7
  have z8 := zero_high_zero_emit (a 8) (b 8) (a 9) _q8 _e8
  have qb7 : 10 ≤ a 7+b 7 := by omega
  clear cap bit _q1 _q2 _q3 _q4 _q5 _q6 _q7 _q8
    _e1 _e2 _e3 _e4 _e5 _e6 _e7 _e8
  have hE : (a 8 = 0 ∧ b 8 = 0) ∨ (a 8 = 5 ∧ b 8 = 1) := by
    rcases hd with hd | hd <;> omega
  have hG : a 6 = 4 ∨ a 6 = 7 := by
    rcases hE with hE | hE <;> omega
  have hH : a 5 = 13 ∨ a 5 = 16 := by omega
  have hI : a 4 = 6 ∨ a 4 = 7 := by
    rcases hH with h13 | h16 <;> rcases z4 with z4 | z4 <;> omega
  have hJ : a 3 = 13 := by
    rcases hI with h6 | h7 <;> rcases z3 with z3 | z3 <;> omega
  have hK : a 2 = 6 := by omega
  have hL : a 1 = 12 := by rcases z1 with z1 | z1 <;> omega
  have hP : (a 0 = 4 ∧ beta = 0) ∨ (a 0 = 13 ∧ beta = 1) := by
    have hb : beta = 0 ∨ beta = 1 := by omega
    rcases hb with h0 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  unfold SecondNumbers
  refine ⟨hP,hL,hK,hJ,?_,?_,?_⟩
  · rcases z1 with z1 | z1 <;> omega
  · omega
  · rcases hG with h4 | h7
    · have hi : a 4 = 6 := by rcases z4 with z4 | z4 <;> omega
      exact Or.inl (by omega)
    · have hi : a 4 = 7 := by rcases z4 with z4 | z4 <;> omega
      exact Or.inr (by omega)

private theorem second_after (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hg : Growths s) (hf : LiveAfter s) (hd : a 9 = 0 ∨ a 9 = 11) :
    SevenAfter t ∨ FourAfter t := by
  rcases hg with ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8⟩
  rcases hf with ⟨beta,hbeta,p,l,k,j,i,h,g,f,e⟩
  have cap : ∀ r, r < 9 → a r ≤ 18 := fun r hr => (ht r hr).1
  have bit : ∀ r, r < 9 → (t r).high ≤ 1 := fun r hr => (ht r hr).2.2.1
  have q0 : (a 0+(t 0).high)/10 = beta :=
    (ht 0 (by decide)).2.2.2.1.trans p.2.1
  have em0 : (a 0+0)%10+(8+beta) = a 1 :=
    emit_o (s 0) (t 0) (a 0) (a 1) 0 (8+beta)
      (he 0 (by decide)) o0 p.1 p.2.2
  have q1 : (a 1+(t 1).high)/10 = 1 :=
    (ht 1 (by decide)).2.2.2.1.trans l.2
  have em1 : (a 1+1)%10+(a 1+(t 1).high)%10 = a 2 :=
    emit_n (s 1) (t 1) (a 1) (a 2) 1
      (he 1 (by decide)) o1 l.1
  have q2 : (a 2+(t 2).high)/10 = 0 :=
    (ht 2 (by decide)).2.2.2.1.trans k.2
  have em2 : (a 2+0)%10+(a 2+(t 2).high)%10 = a 3 :=
    emit_n (s 2) (t 2) (a 2) (a 3) 0
      (he 2 (by decide)) o2 k.1
  have q3 : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide)).2.2.2.1.trans j.2
  have em3 : (a 3+0)%10+(a 3+(t 3).high)%10 = a 4 :=
    emit_n (s 3) (t 3) (a 3) (a 4) 0
      (he 3 (by decide)) o3 j.1
  have q4 : (a 4+(t 4).high)/10 = 0 :=
    (ht 4 (by decide)).2.2.2.1.trans i.2
  have em4 : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 :=
    emit_n (s 4) (t 4) (a 4) (a 5) 1
      (he 4 (by decide)) o4 i.1
  have q5 : (a 5+(t 5).high)/10 = 1 :=
    (ht 5 (by decide)).2.2.2.1.trans h.2.1
  have em5 : (a 5+1)%10+0 = a 6 :=
    emit_o (s 5) (t 5) (a 5) (a 6) 1 (0)
      (he 5 (by decide)) o5 h.1 h.2.2
  have q6 : (a 6+(t 6).high)/10 = 0 :=
    (ht 6 (by decide)).2.2.2.1.trans g.2
  have em6 : (a 6+0)%10+(a 6+(t 6).high)%10 = a 7 :=
    emit_n (s 6) (t 6) (a 6) (a 7) 0
      (he 6 (by decide)) o6 g.1
  have q7 : (a 7+(t 7).high)/10 = 1 :=
    (ht 7 (by decide)).2.2.2.1.trans f.2.1
  have em7 : (a 7+1)%10+0 = a 8 :=
    emit_o (s 7) (t 7) (a 7) (a 8) 1 (0)
      (he 7 (by decide)) o7 f.1 f.2.2
  have q8 : (a 8+(t 8).high)/10 = 0 :=
    (ht 8 (by decide)).2.2.2.1.trans e.2
  have em8 : (a 8+0)%10+(a 8+(t 8).high)%10 = a 9 :=
    emit_n (s 8) (t 8) (a 8) (a 9) 0
      (he 8 (by decide)) o8 e.1
  have hn := second_numbers a (fun r => (t r).high) beta cap bit hbeta
    q0 q1 q2 q3 q4 q5 q6 q7 q8 em0 em1 em2 em3 em4 em5 em6 em7 em8 hd
  have nl0 : (t 0).low = (a 0+0)/10 := by
    simpa only [p.1] using next_low (s 0) (t 0) (a 0) (ht 0 (by decide))
  have nl1 : (t 1).low = (a 1+1)/10 := by
    simpa only [l.1] using next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
  have nl2 : (t 2).low = (a 2+0)/10 := by
    simpa only [k.1] using next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
  have nl3 : (t 3).low = (a 3+0)/10 := by
    simpa only [j.1] using next_low (s 3) (t 3) (a 3) (ht 3 (by decide))
  have nl4 : (t 4).low = (a 4+1)/10 := by
    simpa only [i.1] using next_low (s 4) (t 4) (a 4) (ht 4 (by decide))
  have nl5 : (t 5).low = (a 5+1)/10 := by
    simpa only [h.1] using next_low (s 5) (t 5) (a 5) (ht 5 (by decide))
  have nl6 : (t 6).low = (a 6+0)/10 := by
    simpa only [g.1] using next_low (s 6) (t 6) (a 6) (ht 6 (by decide))
  have nl7 : (t 7).low = (a 7+1)/10 := by
    simpa only [f.1] using next_low (s 7) (t 7) (a 7) (ht 7 (by decide))
  have nl8 : (t 8).low = (a 8+0)/10 := by
    simpa only [e.1] using next_low (s 8) (t 8) (a 8) (ht 8 (by decide))
  have nd0 := next_delay (s 0) (t 0) (a 0) (ht 0 (by decide)) o0
  have nd5 := next_delay (s 5) (t 5) (a 5) (ht 5 (by decide)) o5
  have nd7 := next_delay (s 7) (t 7) (a 7) (ht 7 (by decide)) o7
  have nb0 := bit 0 (by decide)
  have nb1 := bit 1 (by decide)
  have nb2 := bit 2 (by decide)
  have nb3 := bit 3 (by decide)
  have nb4 := bit 4 (by decide)
  have nb5 := bit 5 (by decide)
  have nb6 := bit 6 (by decide)
  have nb7 := bit 7 (by decide)
  have nb8 := bit 8 (by decide)
  rcases hn with ⟨hp,v1,v2,v3,b1,b2,hfour | hseven⟩
  · rcases hfour with ⟨v4,v5,v6,v7,v8,b3,b4,b6,b7,b8⟩
    have pform :
        ((t 0).low = 0 ∧ (t 0).delay.toNat = 4+(t 0).high) ∨
        ((t 0).low = 1 ∧ (t 0).delay.toNat = 3+(t 0).high) := by
      rcases hp with ⟨v0,hb0⟩ | ⟨v0,hb1⟩
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    apply Or.inr
    refine ⟨pform,?_⟩
    simp only [PortPair,GrowingPorts]
    omega
  · rcases hseven with ⟨v4,v5,v6,v7,v8,b3,b4,b6,b8⟩
    apply Or.inl
    simp only [SevenAfter,PortPair]
    rcases hp with ⟨v0,hb0⟩ | ⟨v0,hb1⟩ <;> omega

private theorem seven_numbers (a b : Nat → Nat) (eta theta : Nat)
    (cap : ∀ r, r < 9 → a r ≤ 18) (bit : ∀ r, r < 9 → b r ≤ 1)
    (_q1 : (a 1+b 1)/10 = 1)
    (_q2 : (a 2+b 2)/10 = 1)
    (_q3 : (a 3+b 3)/10 = 1)
    (_q4 : (a 4+b 4)/10 = 1)
    (_q5 : (a 5+b 5)/10 = eta)
    (_q6 : (a 6+b 6)/10 = 0)
    (_q7 : (a 7+b 7)/10 = theta)
    (_q8 : (a 8+b 8)/10 = 1)
    (_e1 : (a 1+1)%10+(a 1+b 1)%10 = a 2)
    (_e2 : (a 2+0)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+0)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+1)%10+(6+eta) = a 6)
    (_e6 : (a 6+0)%10+(a 6+b 6)%10 = a 7)
    (_e7 : (a 7+1)%10+(4+theta) = a 8)
    (_e8 : (a 8+0)%10+(a 8+b 8)%10 = a 9)
    (hd : a 9 = 0 ∨ a 9 = 11) : a 1 = 18 := by
  have ac0 := cap 0 (by decide)
  have ac1 := cap 1 (by decide)
  have ac2 := cap 2 (by decide)
  have ac3 := cap 3 (by decide)
  have ac4 := cap 4 (by decide)
  have ac5 := cap 5 (by decide)
  have ac6 := cap 6 (by decide)
  have ac7 := cap 7 (by decide)
  have ac8 := cap 8 (by decide)
  have bc0 := bit 0 (by decide)
  have bc1 := bit 1 (by decide)
  have bc2 := bit 2 (by decide)
  have bc3 := bit 3 (by decide)
  have bc4 := bit 4 (by decide)
  have bc5 := bit 5 (by decide)
  have bc6 := bit 6 (by decide)
  have bc7 := bit 7 (by decide)
  have bc8 := bit 8 (by decide)
  have htheta : theta ≤ 1 := by omega
  have heta : eta = 0 ∨ eta = 1 := by omega
  have hE : a 8 = 10 ∨ a 8 = 15 := by
    rcases hd with hd | hd <;> omega
  have hmF := Nat.mod_lt (a 7+1) (by decide : 0 < 10)
  have hE10 : a 8 = 10 := by
    rcases hE with h10 | h15 <;> omega
  have hF : a 7 = 5 ∨ a 7 = 14 := by
    have ht : theta = 0 ∨ theta = 1 := by omega
    rcases ht with h0 | h1 <;> omega
  have hG : a 6 = 2 ∨ a 6 = 7 := by
    rcases hF with h5 | h14 <;> omega
  have hG7 : a 6 = 7 := by
    rcases hG with h2 | h7 <;> omega
  have hH : a 5 = 0 ∨ a 5 = 9 := by
    rcases heta with h0 | h1 <;> omega
  have hI : a 4 = 9 ∨ a 4 = 10 ∨ a 4 = 14 := by
    rcases hH with h0 | h9 <;> omega
  have hJ : a 3 = 14 ∨ a 3 = 16 := by
    rcases hI with h9 | h10 | h14 <;> omega
  have hK : a 2 = 17 ∨ a 2 = 18 := by
    rcases hJ with h14 | h16 <;> omega
  rcases hK with h17 | h18 <;> omega

private theorem seven_after_impossible (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hg : Growths s) (hf : SevenAfter s) (hd : a 9 = 0 ∨ a 9 = 11) : False := by
  rcases hg with ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8⟩
  rcases hf with ⟨pd,l,k,j,i,h,g,f,e⟩
  have cap : ∀ r, r < 9 → a r ≤ 18 := fun r hr => (ht r hr).1
  have bit : ∀ r, r < 9 → (t r).high ≤ 1 := fun r hr => (ht r hr).2.2.1
  have q1 : (a 1+(t 1).high)/10 = 1 :=
    (ht 1 (by decide)).2.2.2.1.trans l.2
  have em1 : (a 1+1)%10+(a 1+(t 1).high)%10 = a 2 :=
    emit_n (s 1) (t 1) (a 1) (a 2) 1
      (he 1 (by decide)) o1 l.1
  have q2 : (a 2+(t 2).high)/10 = 1 :=
    (ht 2 (by decide)).2.2.2.1.trans k.2
  have em2 : (a 2+0)%10+(a 2+(t 2).high)%10 = a 3 :=
    emit_n (s 2) (t 2) (a 2) (a 3) 0
      (he 2 (by decide)) o2 k.1
  have q3 : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide)).2.2.2.1.trans j.2
  have em3 : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 :=
    emit_n (s 3) (t 3) (a 3) (a 4) 1
      (he 3 (by decide)) o3 j.1
  have q4 : (a 4+(t 4).high)/10 = 1 :=
    (ht 4 (by decide)).2.2.2.1.trans i.2
  have em4 : (a 4+0)%10+(a 4+(t 4).high)%10 = a 5 :=
    emit_n (s 4) (t 4) (a 4) (a 5) 0
      (he 4 (by decide)) o4 i.1
  have q5 : (a 5+(t 5).high)/10 = (s 5).high :=
    (ht 5 (by decide)).2.2.2.1
  have em5 : (a 5+1)%10+(6+(s 5).high) = a 6 :=
    emit_o (s 5) (t 5) (a 5) (a 6) 1 (6+(s 5).high)
      (he 5 (by decide)) o5 h.1 h.2
  have q6 : (a 6+(t 6).high)/10 = 0 :=
    (ht 6 (by decide)).2.2.2.1.trans g.2
  have em6 : (a 6+0)%10+(a 6+(t 6).high)%10 = a 7 :=
    emit_n (s 6) (t 6) (a 6) (a 7) 0
      (he 6 (by decide)) o6 g.1
  have q7 : (a 7+(t 7).high)/10 = (s 7).high :=
    (ht 7 (by decide)).2.2.2.1
  have em7 : (a 7+1)%10+(4+(s 7).high) = a 8 :=
    emit_o (s 7) (t 7) (a 7) (a 8) 1 (4+(s 7).high)
      (he 7 (by decide)) o7 f.1 f.2
  have q8 : (a 8+(t 8).high)/10 = 1 :=
    (ht 8 (by decide)).2.2.2.1.trans e.2
  have em8 : (a 8+0)%10+(a 8+(t 8).high)%10 = a 9 :=
    emit_n (s 8) (t 8) (a 8) (a 9) 0
      (he 8 (by decide)) o8 e.1
  have hL := seven_numbers a (fun r => (t r).high)
    (s 5).high (s 7).high cap bit q1 q2 q3 q4 q5 q6 q7 q8 em1 em2 em3 em4 em5 em6 em7 em8 hd
  have ep : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,o0,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have hm := Nat.mod_lt (a 0+(s 0).low) (by decide : 0 < 10)
  omega

private def ThirdNumbers (a b : Nat → Nat) : Prop :=
  a 0 = 9 ∧ a 1 = 14 ∧ a 2 = 10 ∧ a 3 = 0 ∧ a 4 = 2 ∧
  a 5 = 5 ∧ a 6 = 9 ∧ a 7 = 9 ∧ a 8 = 0 ∧
  b 0 = 1 ∧ b 1 = 1 ∧ b 2 = 0 ∧ b 3 = 1

private theorem four_numbers (a b : Nat → Nat) (pl ph pd eta : Nat)
    (cap : ∀ r, r < 9 → a r ≤ 18) (bit : ∀ r, r < 9 → b r ≤ 1)
    (hp : (pl = 0 ∧ pd = 4+ph) ∨ (pl = 1 ∧ pd = 3+ph))
    (_q0 : (a 0+b 0)/10 = ph)
    (_q1 : (a 1+b 1)/10 = 1)
    (_q2 : (a 2+b 2)/10 = 1)
    (_q3 : (a 3+b 3)/10 = 0)
    (_q4 : (a 4+b 4)/10 = 0)
    (_q5 : (a 5+b 5)/10 = eta)
    (_q6 : (a 6+b 6)/10 = 1)
    (_q7 : (a 7+b 7)/10 = 1)
    (_q8 : (a 8+b 8)/10 = 0)
    (_e0 : (a 0+pl)%10+(pd) = a 1)
    (_e1 : (a 1+1)%10+(a 1+b 1)%10 = a 2)
    (_e2 : (a 2+0)%10+(a 2+b 2)%10 = a 3)
    (_e3 : (a 3+1)%10+(a 3+b 3)%10 = a 4)
    (_e4 : (a 4+0)%10+(a 4+b 4)%10 = a 5)
    (_e5 : (a 5+1)%10+(3+eta) = a 6)
    (_e6 : (a 6+0)%10+(a 6+b 6)%10 = a 7)
    (_e7 : (a 7+1)%10+(0) = a 8)
    (_e8 : (a 8+0)%10+(a 8+b 8)%10 = a 9)
    (hd : a 9 = 0 ∨ a 9 = 11) : ThirdNumbers a b := by
  have ac0 := cap 0 (by decide)
  have ac1 := cap 1 (by decide)
  have ac2 := cap 2 (by decide)
  have ac3 := cap 3 (by decide)
  have ac4 := cap 4 (by decide)
  have ac5 := cap 5 (by decide)
  have ac6 := cap 6 (by decide)
  have ac7 := cap 7 (by decide)
  have ac8 := cap 8 (by decide)
  have bc0 := bit 0 (by decide)
  have bc1 := bit 1 (by decide)
  have bc2 := bit 2 (by decide)
  have bc3 := bit 3 (by decide)
  have bc4 := bit 4 (by decide)
  have bc5 := bit 5 (by decide)
  have bc6 := bit 6 (by decide)
  have bc7 := bit 7 (by decide)
  have bc8 := bit 8 (by decide)
  have heta : eta = 0 ∨ eta = 1 := by omega
  have hph : ph = 0 ∨ ph = 1 := by omega
  have hF : a 7 = 9 ∨ a 7 = 14 := by
    rcases hd with hd | hd <;> omega
  have hG : a 6 = 9 ∨ a 6 = 14 ∨ a 6 = 17 := by
    rcases hF with h9 | h14 <;> omega
  have hmH := Nat.mod_lt (a 5+1) (by decide : 0 < 10)
  have hG9 : a 6 = 9 := by
    rcases heta with heta | heta <;>
      rcases hG with h9 | h14 | h17 <;> omega
  have hH : a 5 = 5 ∨ a 5 = 14 := by
    rcases heta with h0 | h1 <;> omega
  have hI : a 4 = 2 ∨ a 4 = 7 := by
    rcases hH with h5 | h14 <;> omega
  have hJ : a 3 = 0 ∨ a 3 = 3 := by
    rcases hI with h2 | h7 <;> omega
  have hK : a 2 = 10 ∨ a 2 = 11 := by
    rcases hJ with h0 | h3 <;> omega
  have hL : a 1 = 14 ∨ a 1 = 15 := by
    rcases hK with h10 | h11 <;> omega
  have hmP := Nat.mod_lt (a 0+pl) (by decide : 0 < 10)
  have hP : a 0 = 9 ∧ pl = 0 ∧ ph = 1 ∧ pd = 5 ∧ a 1 = 14 := by
    rcases hp with ⟨hpl,hpd⟩ | ⟨hpl,hpd⟩
    · rcases hph with h0 | h1 <;>
        rcases hL with h14 | h15 <;> omega
    · rcases hph with h0 | h1 <;>
        rcases hL with h14 | h15 <;> omega
  rcases hP with ⟨v0,hpl,hph1,hpd,v1⟩
  have v2 : a 2 = 10 := by
    rcases hK with h10 | h11 <;> omega
  have v3 : a 3 = 0 := by
    rcases hJ with h0 | h3 <;> omega
  have v4 : a 4 = 2 := by
    rcases hI with h2 | h7 <;> omega
  have v5 : a 5 = 5 := by
    rcases hH with h5 | h14 <;> omega
  unfold ThirdNumbers
  omega

private theorem four_after_next (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hg : Growths s) (hf : FourAfter s) (hd : a 9 = 0 ∨ a 9 = 11) :
    FinalStrip t := by
  rcases hg with ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8⟩
  rcases hf with ⟨p,l,k,j,i,h,g,f,e⟩
  have cap : ∀ r, r < 9 → a r ≤ 18 := fun r hr => (ht r hr).1
  have bit : ∀ r, r < 9 → (t r).high ≤ 1 := fun r hr => (ht r hr).2.2.1
  have q0 : (a 0+(t 0).high)/10 = (s 0).high :=
    (ht 0 (by decide)).2.2.2.1
  have em0 : (a 0+(s 0).low)%10+((s 0).delay.toNat) = a 1 :=
    emit_o (s 0) (t 0) (a 0) (a 1) (s 0).low ((s 0).delay.toNat)
      (he 0 (by decide)) o0 rfl rfl
  have q1 : (a 1+(t 1).high)/10 = 1 :=
    (ht 1 (by decide)).2.2.2.1.trans l.2
  have em1 : (a 1+1)%10+(a 1+(t 1).high)%10 = a 2 :=
    emit_n (s 1) (t 1) (a 1) (a 2) 1
      (he 1 (by decide)) o1 l.1
  have q2 : (a 2+(t 2).high)/10 = 1 :=
    (ht 2 (by decide)).2.2.2.1.trans k.2
  have em2 : (a 2+0)%10+(a 2+(t 2).high)%10 = a 3 :=
    emit_n (s 2) (t 2) (a 2) (a 3) 0
      (he 2 (by decide)) o2 k.1
  have q3 : (a 3+(t 3).high)/10 = 0 :=
    (ht 3 (by decide)).2.2.2.1.trans j.2
  have em3 : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 :=
    emit_n (s 3) (t 3) (a 3) (a 4) 1
      (he 3 (by decide)) o3 j.1
  have q4 : (a 4+(t 4).high)/10 = 0 :=
    (ht 4 (by decide)).2.2.2.1.trans i.2
  have em4 : (a 4+0)%10+(a 4+(t 4).high)%10 = a 5 :=
    emit_n (s 4) (t 4) (a 4) (a 5) 0
      (he 4 (by decide)) o4 i.1
  have q5 : (a 5+(t 5).high)/10 = (s 5).high :=
    (ht 5 (by decide)).2.2.2.1
  have em5 : (a 5+1)%10+(3+(s 5).high) = a 6 :=
    emit_o (s 5) (t 5) (a 5) (a 6) 1 (3+(s 5).high)
      (he 5 (by decide)) o5 h.1 h.2
  have q6 : (a 6+(t 6).high)/10 = 1 :=
    (ht 6 (by decide)).2.2.2.1.trans g.2
  have em6 : (a 6+0)%10+(a 6+(t 6).high)%10 = a 7 :=
    emit_n (s 6) (t 6) (a 6) (a 7) 0
      (he 6 (by decide)) o6 g.1
  have q7 : (a 7+(t 7).high)/10 = 1 :=
    (ht 7 (by decide)).2.2.2.1.trans f.2.1
  have em7 : (a 7+1)%10+(0) = a 8 :=
    emit_o (s 7) (t 7) (a 7) (a 8) 1 (0)
      (he 7 (by decide)) o7 f.1 f.2.2
  have q8 : (a 8+(t 8).high)/10 = 0 :=
    (ht 8 (by decide)).2.2.2.1.trans e.2
  have em8 : (a 8+0)%10+(a 8+(t 8).high)%10 = a 9 :=
    emit_n (s 8) (t 8) (a 8) (a 9) 0
      (he 8 (by decide)) o8 e.1
  have hn := four_numbers a (fun r => (t r).high)
    (s 0).low (s 0).high (s 0).delay.toNat (s 5).high cap bit p
    q0 q1 q2 q3 q4 q5 q6 q7 q8 em0 em1 em2 em3 em4 em5 em6 em7 em8 hd
  rcases hn with ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,b0,b1,b2,b3⟩
  have nd0 := next_delay (s 0) (t 0) (a 0) (ht 0 (by decide)) o0
  have nl1 : (t 1).low = (a 1+1)/10 := by
    simpa only [l.1] using next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
  have nl2 : (t 2).low = (a 2+0)/10 := by
    simpa only [k.1] using next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
  change a 0 = 9 at v0
  change a 1 = 14 at v1
  change a 2 = 10 at v2
  change (t 0).high = 1 at b0
  change (t 1).high = 1 at b1
  change (t 2).high = 0 at b2
  change (t 3).high = 1 at b3
  have hd0 : (t 0).delay.toNat = 0 := by simpa [v0,b0] using nd0
  have hl1 : (t 1).low = 1 := by simpa [v1] using nl1
  have hl2 : (t 2).low = 1 := by simpa [v2] using nl2
  exact ⟨hd0,⟨hl1,b1⟩,⟨hl2,b2⟩,b3⟩

/-- Four consecutive columns of the same original nine-row cascade.
The fourth binary premise is retained with the uniform four-column API,
although the final contradiction only needs its original P/L/K/J steps. -/
theorem high_H_four_columns_impossible
    (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (ht : ∀ c, c < 4 → ∀ r, r < 9 →
      Transition (s c r) (a c r) (s (c+1) r))
    (he : ∀ c, c < 4 → ∀ r, r < 9 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (hf : HighHFamily (s 0))
    (hbinary : ∀ c, c < 4 → a c 9 = 0 ∨ a c 9 = 11) : False := by
  have g0 : Growths (s 0) := hf.1
  have g1 := growth_next (s 0) (s 1) (a 0) (ht 0 (by decide)) g0
  have first := first_after (s 0) (s 1) (a 0)
    (ht 0 (by decide)) (he 0 (by decide)) hf (hbinary 0 (by decide))
  rcases first with h6 | h9 | hl | hc
  · exact six_after_impossible (s 1) (s 2) (a 1)
      (ht 1 (by decide)) (he 1 (by decide)) g1 h6 (hbinary 1 (by decide))
  · exact nine_after_impossible (s 1) (s 2) (a 1)
      (ht 1 (by decide)) (he 1 (by decide)) g1 h9
  · exact low_strip_impossible (s 1) (s 2) (a 1)
      (ht 1 (by decide)) (he 1 (by decide)) g1 hl
  · have g2 := growth_next (s 1) (s 2) (a 1) (ht 1 (by decide)) g1
    have second := second_after (s 1) (s 2) (a 1)
      (ht 1 (by decide)) (he 1 (by decide)) g1 hc (hbinary 1 (by decide))
    rcases second with h7 | h4
    · exact seven_after_impossible (s 2) (s 3) (a 2)
        (ht 2 (by decide)) (he 2 (by decide)) g2 h7 (hbinary 2 (by decide))
    · have g3 := growth_next (s 2) (s 3) (a 2) (ht 2 (by decide)) g2
      have final := four_after_next (s 2) (s 3) (a 2)
        (ht 2 (by decide)) (he 2 (by decide)) g2 h4 (hbinary 2 (by decide))
      exact final_strip_impossible (s 3) (s 4) (a 3)
        (ht 3 (by decide)) (he 3 (by decide)) g3 final

#print axioms high_H_four_columns_impossible
end Direct196Overflow.AZeroHighHFourColumn
