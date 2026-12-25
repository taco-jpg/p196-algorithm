import P196.Direct196Overflow.AZeroLowGSuccessorControl

/-!
Necessary continuation of the exact two-column control endpoint.
The third column remains on one shared original tuple. This theorem
does not exclude the LowG family or assert complete physical words.
-/
namespace Direct196Overflow.AZeroLowGControlContinuation
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
set_option autoImplicit false
set_option Elab.async false

def ThirdPorts (s : Nat → State) : Prop :=
  (s 0).high ≤ 1 ∧ (s 1).high ≤ 1 ∧ (s 6).high ≤ 1 ∧
  Port (s 0) 1 0 (s 0).high (1+(s 0).high) ∧
  Port (s 1) 1 0 (s 1).high (5+(s 1).high) ∧
  Port (s 2) 0 1 0 0 ∧ Port (s 3) 0 1 1 0 ∧
  Port (s 4) 0 0 1 0 ∧ Port (s 5) 0 0 1 0 ∧
  Port (s 6) 1 0 (s 6).high (5+(s 6).high) ∧
  Port (s 7) 0 0 1 0 ∧ Port (s 8) 1 1 1 0 ∧
  Port (s 9) 0 0 0 0

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 :=
  congrArg State.low ht.2.2.2.2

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

private theorem tail_scalar
    (g f e d bg bf be : Nat)
    (_hg : g ≤ 18) (_hf : f ≤ 18) (_he : e ≤ 18)
    (_hbg : bg ≤ 1) (_hbf : bf ≤ 1) (_hbe : be ≤ 1)
    (_qg : (g+bg)/10 = 1) (_qf : (f+bf)/10 = 1) (_qe : (e+be)/10 = 0)
    (_eg : g%10+(g+bg)%10 = f)
    (_ef : (f+1)%10 = e) (_ee : e%10+(e+be)%10 = d)
    (hd : d = 0 ∨ d = 11) : g = 9 ∨ g = 14 ∨ g = 17 := by
  rcases hd with hd | hd <;> omega

private theorem low_growing_five
    (q b : Nat) (_hb : b ≤ 1)
    (_hq : (q+b)/10 = 0) (_he : (q+1)%10+3 = 9) : q = 5 := by
  omega

private theorem zero_zero_five
    (q b : Nat) (_hb : b ≤ 1)
    (_hq : (q+b)/10 = 0) (_he : q%10+(q+b)%10 = 5) :
    q = 2 ∧ b = 1 := by
  omega

private theorem one_zero_two
    (q b : Nat) (_hb : b ≤ 1)
    (_hq : (q+b)/10 = 0) (_he : (q+1)%10+(q+b)%10 = 2) :
    q = 0 ∧ b = 1 := by
  omega

private theorem one_one_zero
    (q b : Nat) (_hb : b ≤ 1)
    (_hq : (q+b)/10 = 1) (_he : (q+1)%10+(q+b)%10 = 0) :
    q = 9 ∧ b = 1 := by
  omega

private theorem one_one_nine
    (q b : Nat) (_hbound : q ≤ 18) (_hb : b ≤ 1)
    (_hq : (q+b)/10 = 1) (_he : (q+1)%10+(q+b)%10 = 9) :
    q = 14 ∧ b = 0 := by
  omega

private theorem zero_low_growing
    (q b d c : Nat) (_hq : (q+b)/10 = 0)
    (_he : q%10+d = c+d) : q = c := by
  omega

private theorem forced_inputs
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : EndPorts s) (hb : a 10 = 0 ∨ a 10 = 11) :
    (a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 14 ∧ a 3 = 9 ∧
      a 4 = 0 ∧ a 5 = 2 ∧ a 6 = 5 ∧ a 7 = 9 ∧
      a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0) ∧
    ((t 2).high = 0 ∧ (t 3).high = 1 ∧ (t 4).high = 1 ∧
      (t 5).high = 1 ∧ (t 7).high = 1 ∧
      (t 8).high = 1 ∧ (t 9).high = 0) := by
  rcases hp with ⟨r,p,l,k,j,i,h,g,f,e⟩
  have q0 := (ht 0 (by decide)).2.2.2.1.trans r.2.2.1
  have q1 := (ht 1 (by decide)).2.2.2.1.trans p.2.2.1
  have q2 := (ht 2 (by decide)).2.2.2.1.trans l.2.2.1
  have q3 := (ht 3 (by decide)).2.2.2.1.trans k.2.2.1
  have q4 := (ht 4 (by decide)).2.2.2.1.trans j.2.2.1
  have q5 := (ht 5 (by decide)).2.2.2.1.trans i.2.2.1
  have q6 := (ht 6 (by decide)).2.2.2.1.trans h.2.2.1
  have q7 := (ht 7 (by decide)).2.2.2.1.trans g.2.2.1
  have q8 := (ht 8 (by decide)).2.2.2.1.trans f.2.2.1
  have q9 := (ht 9 (by decide)).2.2.2.1.trans e.2.2.1
  have em0 : a 0%10+4 = a 1 := by
    simpa only [emit,r.1,Nat.one_ne_zero,if_false,r.2.1,r.2.2.2,Nat.add_zero]
      using he 0 (by decide)
  have em1 : a 1%10+9 = a 2 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.1,p.2.2.2,Nat.add_zero]
      using he 1 (by decide)
  have em2 : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 2 (by decide)
  have em3 : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 3 (by decide)
  have em4 : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide)
  have em5 : a 5%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero] using he 5 (by decide)
  have em6 : (a 6+1)%10+3 = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2]
      using he 6 (by decide)
  have em7 : a 7%10+(a 7+(t 7).high)%10 = a 8 := by
    simpa only [emit,g.1,if_true,g.2.1,Nat.add_zero] using he 7 (by decide)
  have em8 : (a 8+1)%10 = a 9 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,f.2.2.2,Nat.add_zero]
      using he 8 (by decide)
  have em9 : a 9%10+(a 9+(t 9).high)%10 = a 10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero] using he 9 (by decide)
  have casesG := tail_scalar (a 7) (a 8) (a 9) (a 10)
    (t 7).high (t 8).high (t 9).high
    (ht 7 (by decide)).1 (ht 8 (by decide)).1 (ht 9 (by decide)).1
    (ht 7 (by decide)).2.2.1 (ht 8 (by decide)).2.2.1 (ht 9 (by decide)).2.2.1
    q7 q8 q9 em7 em8 em9 hb
  have upperG : a 7 ≤ 12 := by
    have hm := Nat.mod_lt (a 6+1) (by decide : 0 < 10)
    omega
  have ha7 : a 7 = 9 := by
    rcases casesG with h9 | h14 | h17
    · exact h9
    · omega
    · omega
  have ht7 : (t 7).high = 1 := by
    have hbit := (ht 7 (by decide)).2.2.1
    rw [ha7] at q7
    omega
  have ha8 : a 8 = 9 := by
    simpa only [ha7,ht7,Nat.reduceAdd,Nat.reduceMod] using em7.symm
  have ht8 : (t 8).high = 1 := by
    have hbit := (ht 8 (by decide)).2.2.1
    rw [ha8] at q8
    omega
  have ha9 : a 9 = 0 := by
    simpa only [ha8,Nat.reduceAdd,Nat.reduceMod] using em8.symm
  have em9' : (t 9).high%10 = a 10 := by
    simpa only [ha9,Nat.zero_mod,Nat.zero_add] using em9
  have ht9 : (t 9).high = 0 := by
    have hbit := (ht 9 (by decide)).2.2.1
    rcases hb with h0 | h11 <;> omega
  have ha10 : a 10 = 0 := by
    simpa only [ht9,Nat.zero_mod] using em9'.symm
  have ha6 := low_growing_five (a 6) (t 6).high
    (ht 6 (by decide)).2.2.1 q6 (em6.trans ha7)
  obtain ⟨ha5,ht5⟩ := zero_zero_five (a 5) (t 5).high
    (ht 5 (by decide)).2.2.1 q5 (em5.trans ha6)
  obtain ⟨ha4,ht4⟩ := one_zero_two (a 4) (t 4).high
    (ht 4 (by decide)).2.2.1 q4 (em4.trans ha5)
  obtain ⟨ha3,ht3⟩ := one_one_zero (a 3) (t 3).high
    (ht 3 (by decide)).2.2.1 q3 (em3.trans ha4)
  obtain ⟨ha2,ht2⟩ := one_one_nine (a 2) (t 2).high
    (ht 2 (by decide)).1 (ht 2 (by decide)).2.2.1 q2 (em2.trans ha3)
  have ha1 := zero_low_growing (a 1) (t 1).high 9 5 q1 (em1.trans ha2)
  have ha0 := zero_low_growing (a 0) (t 0).high 4 1 q0 (em0.trans ha1)
  exact ⟨⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7,ha8,ha9,ha10⟩,
    ⟨ht2,ht3,ht4,ht5,ht7,ht8,ht9⟩⟩

/-- Every binary-D continuation of the exact ending tuple has these
eleven input coefficients and the correlated successor ports. -/
theorem endpoint_binary_column_forces
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : EndPorts s) (hb : a 10 = 0 ∨ a 10 = 11) :
    (a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 14 ∧ a 3 = 9 ∧
      a 4 = 0 ∧ a 5 = 2 ∧ a 6 = 5 ∧ a 7 = 9 ∧
      a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0) ∧ ThirdPorts t := by
  obtain ⟨hc,hbnd⟩ := forced_inputs s t a ht he hp hb
  rcases hc with ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7,ha8,ha9,ha10⟩
  rcases hbnd with ⟨ht2,ht3,ht4,ht5,ht7,ht8,ht9⟩
  rcases hp with ⟨r,p,l,k,j,i,h,g,f,e⟩
  have hb0 := (ht 0 (by decide)).2.2.1
  have hb1 := (ht 1 (by decide)).2.2.1
  have hb6 := (ht 6 (by decide)).2.2.1
  refine ⟨⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7,ha8,ha9,ha10⟩,
    hb0,hb1,hb6,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact next_growing_port (s 0) (t 0) (a 0) 0 (t 0).high (1+(t 0).high)
      (ht 0 (by decide)) r.1
      (by simp only [ha0,r.2.1,Nat.add_zero,Nat.reduceDiv]) rfl
      (by rw [ha0]; exact Nat.mod_eq_of_lt (by omega))
  · exact next_growing_port (s 1) (t 1) (a 1) 0 (t 1).high (5+(t 1).high)
      (ht 1 (by decide)) p.1
      (by simp only [ha1,p.2.1,Nat.add_zero,Nat.reduceDiv]) rfl
      (by rw [ha1]; exact Nat.mod_eq_of_lt (by omega))
  · exact next_nongrowth_port (s 2) (t 2) (a 2) 1 0 (ht 2 (by decide)) l.1
      (by simp only [ha2,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) ht2
  · exact next_nongrowth_port (s 3) (t 3) (a 3) 1 1 (ht 3 (by decide)) k.1
      (by simp only [ha3,k.2.1,Nat.reduceAdd,Nat.reduceDiv]) ht3
  · exact next_nongrowth_port (s 4) (t 4) (a 4) 0 1 (ht 4 (by decide)) j.1
      (by simp only [ha4,j.2.1,Nat.reduceAdd,Nat.reduceDiv]) ht4
  · exact next_nongrowth_port (s 5) (t 5) (a 5) 0 1 (ht 5 (by decide)) i.1
      (by simp only [ha5,i.2.1,Nat.add_zero,Nat.reduceDiv]) ht5
  · exact next_growing_port (s 6) (t 6) (a 6) 0 (t 6).high (5+(t 6).high)
      (ht 6 (by decide)) h.1
      (by simp only [ha6,h.2.1,Nat.reduceAdd,Nat.reduceDiv]) rfl
      (by rw [ha6]; exact Nat.mod_eq_of_lt (by omega))
  · exact next_nongrowth_port (s 7) (t 7) (a 7) 0 1 (ht 7 (by decide)) g.1
      (by simp only [ha7,g.2.1,Nat.add_zero,Nat.reduceDiv]) ht7
  · exact next_growing_port (s 8) (t 8) (a 8) 1 1 0 (ht 8 (by decide)) f.1
      (by simp only [ha8,f.2.1,Nat.reduceAdd,Nat.reduceDiv]) ht8
      (by simp only [ha8,ht8,Nat.reduceAdd,Nat.reduceMod])
  · exact next_nongrowth_port (s 9) (t 9) (a 9) 0 0 (ht 9 (by decide)) e.1
      (by simp only [ha9,e.2.1,Nat.add_zero,Nat.reduceDiv]) ht9

#print axioms endpoint_binary_column_forces
end Direct196Overflow.AZeroLowGControlContinuation
