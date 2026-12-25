import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
The low-G suffix has an essential G9 branch. This module preserves that
branch, excludes the low-H family after two shared original columns,
and gives an explicit continuation for the high-H family.
No complete physical word or ordinary196 orbit is asserted by the witness.
-/
namespace Direct196Overflow.AZeroLowGSmallDelay
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

/-- Row order P,L,K,J,I,H,G,F,E. -/
def LowGFamily (s : Nat → State) (eta : Nat) : Prop :=
  ((s 0).overflow = 1 ∧ (s 0).low = 1 ∧ (s 0).high = 0 ∧ (s 0).delay.toNat = 1) ∧
  ((s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 1 ∧ (s 5).low = 1 ∧ (s 5).high = eta ∧
    (s 5).delay.toNat = 3+eta) ∧
  ((s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 0) ∧
  ((s 7).overflow = 1 ∧ (s 7).low = 1 ∧ (s 7).high = 1 ∧ (s 7).delay.toNat = 0) ∧
  ((s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)

instance (s : Nat → State) (eta : Nat) : Decidable (LowGFamily s eta) := by
  unfold LowGFamily
  infer_instance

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

private theorem low_G_tail_scalar
    (g f e d bg bf be : Nat)
    (_hg : g ≤ 18) (_hf : f ≤ 18) (_he : e ≤ 18)
    (_hbg : bg ≤ 1) (_hbf : bf ≤ 1) (_hbe : be ≤ 1)
    (_qg : (g+bg)/10 = 0) (_qf : (f+bf)/10 = 1) (_qe : (e+be)/10 = 0)
    (_eg : (g+1)%10+(g+bg)%10 = f)
    (_ef : (f+1)%10 = e) (_ee : e%10+(e+be)%10 = d)
    (hd : d = 0 ∨ d = 11) : g = 4 ∨ g = 6 ∨ g = 9 := by
  rcases hd with hd | hd <;> omega

private theorem low_H_prefix_scalar
    (p l k j i h g bp bl bk bj bi bh : Nat)
    (_p : p ≤ 18) (_l : l ≤ 18) (_k : k ≤ 18)
    (_j : j ≤ 18) (_i : i ≤ 18) (_h : h ≤ 18)
    (_bp : bp ≤ 1) (_bl : bl ≤ 1) (_bk : bk ≤ 1)
    (_bj : bj ≤ 1) (_bi : bi ≤ 1) (_bh : bh ≤ 1)
    (_qp : (p+bp)/10 = 0) (_ql : (l+bl)/10 = 1)
    (_qk : (k+bk)/10 = 0) (_qj : (j+bj)/10 = 0)
    (_qi : (i+bi)/10 = 0) (_qh : (h+bh)/10 = 0)
    (_ep : (p+1)%10+1 = l)
    (_el : l%10+(l+bl)%10 = k)
    (_ek : (k+1)%10+(k+bk)%10 = j)
    (_ej : j%10+(j+bj)%10 = i)
    (_ei : (i+1)%10+(i+bi)%10 = h)
    (_eh : (h+1)%10+3 = g)
    (hg : g = 4 ∨ g = 6 ∨ g = 9) :
    p = 8 ∧ l = 10 ∧ k = 0 ∧ j = 1 ∧ bl = 0 ∧ bk = 0 ∧ bj = 0 := by
  have qlimits : p+bp < 10 ∧ 10 ≤ l+bl ∧ k+bk < 10 ∧
      j+bj < 10 ∧ i+bi < 10 ∧ h+bh < 10 := by
    clear _ep _el _ek _ej _ei _eh hg
    omega
  rcases qlimits with ⟨pbound,lbound,kbound,jbound,ibound,hbound⟩
  clear _qp _ql _qk _qj _qi _qh
  rw [Nat.mod_eq_of_lt kbound] at _ek
  have jlt : j < 10 := by omega
  rw [Nat.mod_eq_of_lt jlt,Nat.mod_eq_of_lt jbound] at _ej
  rw [Nat.mod_eq_of_lt ibound] at _ei
  have lmax : l ≤ 10 := by
    have rem : (p+1)%10 < 10 := Nat.mod_lt _ (by decide)
    omega
  have lcases : l = 9 ∨ l = 10 := by omega
  rcases lcases with hl | hl
  · have hbl : bl = 1 := by omega
    have hk : k = 9 := by
      simpa only [hl,hbl,Nat.reduceAdd,Nat.reduceMod] using _el.symm
    have hbk : bk = 0 := by omega
    have hj : j = 9 := by
      simpa only [hk,hbk,Nat.reduceAdd,Nat.reduceMod] using _ek.symm
    omega
  · have lmod : (l+bl)%10 = bl := by omega
    rw [lmod] at _el
    have hk : k = bl := by
      simpa only [hl,Nat.reduceMod,Nat.zero_add] using _el.symm
    have ksmall : k+1 < 10 := by omega
    rw [Nat.mod_eq_of_lt ksmall] at _ek
    have glow : 4 ≤ g := by rcases hg with hg | hg | hg <;> omega
    have hsmall : h+1 < 10 := by
      by_cases hn : h+1 < 10
      · exact hn
      · have hh : h = 9 := by omega
        have em := _eh
        simp only [hh,Nat.reduceAdd,Nat.reduceMod] at em
        omega
    rw [Nat.mod_eq_of_lt hsmall] at _eh
    have ismall : i+1 < 10 := by
      by_cases hn : i+1 < 10
      · exact hn
      · have hi : i = 9 := by omega
        have hbi : bi = 0 := by omega
        have em := _ei
        simp only [hi,hbi,Nat.reduceAdd,Nat.reduceMod] at em
        omega
    rw [Nat.mod_eq_of_lt ismall] at _ei
    rcases hg with hg | hg | hg <;> omega

private theorem high_delay_strip_scalar
    (l k j bl bk bj : Nat)
    (_hl : 8 ≤ l) (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 0) (_qj : (j+bj)/10 = 0)
    (_el : (l+1)%10+(l+bl)%10 = k)
    (_ek : k%10+(k+bk)%10 = j) : False := by
  omega

private theorem low_H_after
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : LowGFamily s 0) (hb : a 9 = 0 ∨ a 9 = 11) :
    (t 0).overflow = 1 ∧ 8 ≤ (t 0).delay.toNat ∧
    ((t 1).overflow = 0 ∧ (t 1).low = 1 ∧ (t 1).high = 0) ∧
    ((t 2).overflow = 0 ∧ (t 2).low = 0 ∧ (t 2).high = 0) ∧
    (t 3).high = 0 := by
  rcases hp with ⟨p,l,k,j,i,h,g,f,e⟩
  have q0 := (ht 0 (by decide)).2.2.2.1.trans p.2.2.1
  have q1 := (ht 1 (by decide)).2.2.2.1.trans l.2.2
  have q2 := (ht 2 (by decide)).2.2.2.1.trans k.2.2
  have q3 := (ht 3 (by decide)).2.2.2.1.trans j.2.2
  have q4 := (ht 4 (by decide)).2.2.2.1.trans i.2.2
  have q5 := (ht 5 (by decide)).2.2.2.1.trans h.2.2.1
  have q6 := (ht 6 (by decide)).2.2.2.1.trans g.2.2
  have q7 := (ht 7 (by decide)).2.2.2.1.trans f.2.2.1
  have q8 := (ht 8 (by decide)).2.2.2.1.trans e.2.2
  have em0 : (a 0+1)%10+1 = a 1 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.1,p.2.2.2]
      using he 0 (by decide)
  have em1 : a 1%10+(a 1+(t 1).high)%10 = a 2 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using he 1 (by decide)
  have em2 : (a 2+1)%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,k.1,if_true,k.2.1] using he 2 (by decide)
  have em3 : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero]
      using he 3 (by decide)
  have em4 : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,i.1,if_true,i.2.1] using he 4 (by decide)
  have em5 : (a 5+1)%10+3 = a 6 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,Nat.add_zero]
      using he 5 (by decide)
  have em6 : (a 6+1)%10+(a 6+(t 6).high)%10 = a 7 := by
    simpa only [emit,g.1,if_true,g.2.1] using he 6 (by decide)
  have em7 : (a 7+1)%10 = a 8 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,f.2.2.2,Nat.add_zero]
      using he 7 (by decide)
  have em8 : a 8%10+(a 8+(t 8).high)%10 = a 9 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using he 8 (by decide)
  have tail := low_G_tail_scalar (a 6) (a 7) (a 8) (a 9)
    (t 6).high (t 7).high (t 8).high
    (ht 6 (by decide)).1 (ht 7 (by decide)).1 (ht 8 (by decide)).1
    (ht 6 (by decide)).2.2.1 (ht 7 (by decide)).2.2.1 (ht 8 (by decide)).2.2.1
    q6 q7 q8 em6 em7 em8 hb
  obtain ⟨a0,a1,a2,_a3,b1,b2,b3⟩ := low_H_prefix_scalar
    (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 0).high (t 1).high (t 2).high (t 3).high (t 4).high (t 5).high
    (ht 0 (by decide)).1 (ht 1 (by decide)).1 (ht 2 (by decide)).1
    (ht 3 (by decide)).1 (ht 4 (by decide)).1 (ht 5 (by decide)).1
    (ht 0 (by decide)).2.2.1 (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    (ht 3 (by decide)).2.2.1 (ht 4 (by decide)).2.2.1 (ht 5 (by decide)).2.2.1
    q0 q1 q2 q3 q4 q5 em0 em1 em2 em3 em4 em5 tail
  have td := next_delay (s 0) (t 0) (a 0) (ht 0 (by decide)) p.1
  have tb := (ht 0 (by decide)).2.2.1
  have tdl : 8 ≤ (t 0).delay.toNat := by rw [a0] at td; omega
  have tl : (t 1).low = 1 := by
    simpa only [a1,l.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
  have tk : (t 2).low = 0 := by
    simpa only [a2,k.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
  exact ⟨(next_overflow (s 0) (t 0) (a 0) (ht 0 (by decide))).trans p.1,
    tdl,⟨(next_overflow (s 1) (t 1) (a 1) (ht 1 (by decide))).trans l.1,tl,b1⟩,
    ⟨(next_overflow (s 2) (t 2) (a 2) (ht 2 (by decide))).trans k.1,tk,b2⟩,b3⟩

/-- Only the first D is binary; the second column needs P/L/K/J. -/
theorem low_H_two_columns_impossible
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hu : ∀ r, r < 4 → Transition (t r) (b r) (u r))
    (hf : ∀ r, r < 3 → emit (t r) (b r) (u r).high = b (r+1))
    (hp : LowGFamily s 0) (hb : a 9 = 0 ∨ a 9 = 11) : False := by
  obtain ⟨pg,pd,l,k,jh⟩ := low_H_after s t a ht he hp hb
  have e0 : (b 0+(t 0).low)%10+(t 0).delay.toNat = b 1 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using hf 0 (by decide)
  have bl : 8 ≤ b 1 := by omega
  have q1 := (hu 1 (by decide)).2.2.2.1.trans l.2.2
  have q2 := (hu 2 (by decide)).2.2.2.1.trans k.2.2
  have q3 := (hu 3 (by decide)).2.2.2.1.trans jh
  have e1 : (b 1+1)%10+(b 1+(u 1).high)%10 = b 2 := by
    simpa only [emit,l.1,if_true,l.2.1] using hf 1 (by decide)
  have e2 : b 2%10+(b 2+(u 2).high)%10 = b 3 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero] using hf 2 (by decide)
  exact high_delay_strip_scalar (b 1) (b 2) (b 3)
    (u 1).high (u 2).high (u 3).high bl
    (hu 1 (by decide)).2.2.1 (hu 2 (by decide)).2.2.1 (hu 3 (by decide)).2.2.1
    q1 q2 q3 e1 e2

private def natAt (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0
private def witnessPorts : List (List (List Nat)) :=
  [[[1,0,1],[0,1,0],[1,0,0],[0,0,0],[1,0,0],[1,1,4],[1,0,0],[1,1,0],[0,0,0]],[[0,0,8],[1,1,0],[0,0,0],[0,0,0],[0,1,0],[1,1,5],[1,0,0],[1,1,0],[0,0,0]],[[0,0,3],[1,1,0],[0,0,0],[0,0,0],[1,1,0],[1,1,4],[1,0,0],[1,1,0],[0,0,0]]]
private def witnessInputs : List (List Nat) :=
  [[8,10,1,3,6,14,9,9,0,0],[3,11,4,8,16,13,9,9,0,0]]
private def witnessState (k r : Nat) : State :=
  let g := natAt [1,0,0,0,0,1,0,1,0] r
  let p := (((witnessPorts[k]?).getD [])[r]?).getD []
  ⟨g,natAt p 0,natAt p 1,if g = 0 then -1 else Int.ofNat (natAt p 2),true⟩
private def witnessInput (k r : Nat) : Nat :=
  natAt ((witnessInputs[k]?).getD []) r

private def FixedColumn (k : Nat) : Prop :=
  (∀ r : Fin 9, Transition (witnessState k r.val)
    (witnessInput k r.val) (witnessState (k+1) r.val)) ∧
  (∀ r : Fin 9, emit (witnessState k r.val) (witnessInput k r.val)
    (witnessState (k+1) r.val).high = witnessInput k (r.val+1)) ∧
  witnessInput k 9 = 0

private instance (k : Nat) : Decidable (FixedColumn k) := by
  unfold FixedColumn
  infer_instance

private theorem fixed_columns : ∀ k : Fin 2, FixedColumn k.val := by
  decide +kernel

/-- The high-H member admits two binary-D columns. This refutes the
proposed family-wide two-column exclusion, not the P196 conjecture. -/
theorem high_H_two_column_witness :
    ∃ (s t u : Nat → State) (a b : Nat → Nat),
      LowGFamily s 1 ∧
      (∀ r, r < 9 → Transition (s r) (a r) (t r)) ∧
      (∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1)) ∧
      (∀ r, r < 9 → Transition (t r) (b r) (u r)) ∧
      (∀ r, r < 9 → emit (t r) (b r) (u r).high = b (r+1)) ∧
      a 9 = 0 ∧ b 9 = 0 := by
  refine ⟨witnessState 0,witnessState 1,witnessState 2,
    witnessInput 0,witnessInput 1,by decide,?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    exact (fixed_columns ⟨0,by decide⟩).1 ⟨r,hr⟩
  · intro r hr
    exact (fixed_columns ⟨0,by decide⟩).2.1 ⟨r,hr⟩
  · intro r hr
    exact (fixed_columns ⟨1,by decide⟩).1 ⟨r,hr⟩
  · intro r hr
    exact (fixed_columns ⟨1,by decide⟩).2.1 ⟨r,hr⟩
  · exact (fixed_columns ⟨0,by decide⟩).2.2
  · exact (fixed_columns ⟨1,by decide⟩).2.2

#print axioms low_H_two_columns_impossible
#print axioms high_H_two_column_witness
end Direct196Overflow.AZeroLowGSmallDelay
