import P196.Direct196Overflow.AZeroBinaryTailForcing

/-!
SAME-centre exclusions for the saved complementary eta0 family.
These conclusions concern a terminal meeting only. They retain original
Transition/emit data and literal nested terminalCenter joins.
-/
namespace Direct196Overflow.AZeroComplementaryCenter
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailForcing
set_option autoImplicit false
set_option Elab.async false

/-- The five saved complementary eta0 states, with row order R/P/L/K/J/I/H/G/F/E. -/
def ComplementaryFamily (s : Nat → State) : Prop :=
  ((s 0).overflow = 1 ∧
    (((s 0).low = 0 ∧ (s 0).high = 1 ∧ (s 0).delay.toNat = 6) ∨
     ((s 0).low = 0 ∧ (s 0).high = 0 ∧ (s 0).delay.toNat = 7) ∨
     ((s 0).low = 0 ∧ (s 0).high = 1 ∧ (s 0).delay.toNat = 8) ∨
     ((s 0).low = 1 ∧ (s 0).high = 0 ∧ (s 0).delay.toNat = 6) ∨
     ((s 0).low = 1 ∧ (s 0).high = 1 ∧ (s 0).delay.toNat = 7))) ∧
  ((s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).high = 1 ∧
    (s 1).delay.toNat = 0) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high = 0 ∧
    (s 6).delay.toNat = 8) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧ (s 8).high = 1 ∧
    (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 :=
  congrArg State.low ht.2.2.2.2

private theorem next_overflow (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem forced_P_and_L
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ComplementaryFamily s) (hbinary : a 10 = 0 ∨ a 10 = 11) :
    a 1 = 15 ∧ a 2 = 6 := by
  have p := hp.2.1
  have l := hp.2.2.1
  have k := hp.2.2.2.1
  have j := hp.2.2.2.2.1
  have i := hp.2.2.2.2.2.1
  have h := hp.2.2.2.2.2.2.1
  have g := hp.2.2.2.2.2.2.2.1
  have f := hp.2.2.2.2.2.2.2.2.1
  have e := hp.2.2.2.2.2.2.2.2.2
  have ha2 : a 2 = 6 := by
    have hx := binary_tail_complementary_ports_force_six_add_eta
      (fun r => s (r+2)) (fun r => t (r+2)) (fun r => a (r+2)) 0 (by decide)
      (by intro r hr; exact ht (r+2) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
          using he (r+2) (by omega) (by omega))
      l k (Or.inr ⟨j,i⟩) h g f e (by simpa only [Nat.reduceAdd] using hbinary)
    simpa only [Nat.reduceAdd] using hx
  have hb := (ht 1 (by decide) (by decide)).1
  have hh := (ht 1 (by decide) (by decide)).2.2.1
  have hq : (a 1+(t 1).high)/10 = 1 :=
    (ht 1 (by decide) (by decide)).2.2.2.1.trans p.2.2.1
  have hdiv : (a 1+1)/10 = 1 := by omega
  have hem : a 2 = (a 1+1)%10 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.1,p.2.2.2,
      Nat.add_zero,Nat.reduceAdd]
      using (he 1 (by decide) (by decide)).symm
  have hm := Nat.mod_add_div (a 1+1) 10
  rw [hdiv] at hm
  exact ⟨by omega,ha2⟩

/-- Even R would force P14 although the same binary tail forces P15. -/
theorem complementary_even_R_terminal_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ComplementaryFamily s) (hbinary : a 10 = 0 ∨ a 10 = 11)
    (hR : Terminal (s 0) none)
    (hRP : terminalCenter (s 0) none = some (a 1)) : False := by
  have ha := (forced_P_and_L s t a ht he hp hbinary).1
  have hr := hp.1
  have hmeet : (s 0).low = (s 0).high := hR.2
  have hd : (s 0).delay.toNat = 7 := by
    rcases hr.2 with h | h | h | h | h
    · have hl := h.1
      have hh := h.2.1
      omega
    · exact h.2.2
    · have hl := h.1
      have hh := h.2.1
      omega
    · have hl := h.1
      have hh := h.2.1
      omega
    · exact h.2.2
  have hc : terminalCenter (s 0) none = some 14 := by
    simp only [terminalCenter,hr.1,Nat.one_ne_zero,if_false,hd,Nat.reduceMul]
  rw [hc] at hRP
  have ha14 : (14 : Nat) = a 1 := Option.some.inj hRP
  omega

/-- The SAME even-P centre chain forces G17, excluded by the binary G/F/E suffix. -/
theorem complementary_even_P_terminal_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ComplementaryFamily s) (hbinary : a 10 = 0 ∨ a 10 = 11)
    (hP : Terminal (t 1) none)
    (hL : Terminal (t 2) (terminalCenter (t 1) none))
    (hK : Terminal (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none)))
    (hJ : Terminal (t 4)
      (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none))))
    (hI : Terminal (t 5)
      (terminalCenter (t 4) (terminalCenter (t 3)
        (terminalCenter (t 2) (terminalCenter (t 1) none))))) : False := by
  obtain ⟨ha1,ha2⟩ := forced_P_and_L s t a ht he hp hbinary
  have p := hp.2.1
  have l := hp.2.2.1
  have k := hp.2.2.2.1
  have j := hp.2.2.2.2.1
  have i := hp.2.2.2.2.2.1
  have h := hp.2.2.2.2.2.2.1
  have g := hp.2.2.2.2.2.2.2.1
  have f := hp.2.2.2.2.2.2.2.2.1
  have e := hp.2.2.2.2.2.2.2.2.2
  have tpg : (t 1).overflow = 1 :=
    (next_overflow (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))).trans p.1
  have tpl : (t 1).low = 1 := by
    simpa only [ha1,p.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide))
  have tph : (t 1).high = 1 := by
    have hx : (t 1).low = (t 1).high := hP.2
    omega
  have tpd : (t 1).delay.toNat = 6 := by
    have hx := congrArg (fun z : State => z.delay.toNat)
      (ht 1 (by decide) (by decide)).2.2.2.2
    simpa [nextState,p.1,ha1,tph] using hx
  have hcL : terminalCenter (t 1) none = some 12 := by
    simp only [terminalCenter,tpg,Nat.one_ne_zero,if_false,tpd,Nat.reduceMul]
  rw [hcL] at hL
  have tll : (t 2).low = 0 := by
    simpa only [ha2,l.2.1,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
  have tlh : (t 2).high = 1 := by
    have hx : (12+(t 2).low)/10 = (t 2).high := hL.2.2.2
    simpa only [tll,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv] using hx.symm
  have tlg : (t 2).overflow = 0 :=
    (next_overflow (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))).trans l.1
  have ha3 : a 3 = 13 := by
    simpa only [emit,l.1,if_true,ha2,l.2.1,tlh,Nat.reduceAdd,Nat.reduceMod]
      using (he 2 (by decide) (by decide)).symm
  have hcK : terminalCenter (t 2) (terminalCenter (t 1) none) = some 4 := by
    rw [hcL]
    simp [terminalCenter,tlg,tll]
  rw [hcK] at hK
  have tkl : (t 3).low = 1 := by
    simpa only [ha3,k.2.1,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
  have tkh : (t 3).high = 0 := by
    have hx : (4+(t 3).low)/10 = (t 3).high := hK.2.2.2
    simpa only [tkl,Nat.reduceAdd,Nat.reduceDiv] using hx.symm
  have tkg : (t 3).overflow = 0 :=
    (next_overflow (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))).trans k.1
  have ha4 : a 4 = 6 := by
    simpa only [emit,k.1,if_true,ha3,k.2.1,tkh,Nat.reduceAdd,Nat.reduceMod]
      using (he 3 (by decide) (by decide)).symm
  have hcJ : terminalCenter (t 3)
      (terminalCenter (t 2) (terminalCenter (t 1) none)) = some 10 := by
    rw [hcK]
    simp [terminalCenter,tkg,tkl]
  rw [hcJ] at hJ
  have tjl : (t 4).low = 0 := by
    simpa only [ha4,j.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
  have tjh : (t 4).high = 1 := by
    have hx : (10+(t 4).low)/10 = (t 4).high := hJ.2.2.2
    simpa only [tjl,Nat.reduceAdd,Nat.reduceDiv] using hx.symm
  have tjg : (t 4).overflow = 0 :=
    (next_overflow (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))).trans j.1
  have ha5 : a 5 = 14 := by
    simpa only [emit,j.1,if_true,ha4,j.2.1,tjh,Nat.reduceAdd,Nat.reduceMod]
      using (he 4 (by decide) (by decide)).symm
  have hcI : terminalCenter (t 4)
      (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none))) =
      some 0 := by
    rw [hcJ]
    simp [terminalCenter,tjg,tjl]
  rw [hcI] at hI
  have til : (t 5).low = 1 := by
    simpa only [ha5,i.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
  have tih : (t 5).high = 0 := by
    have hx : (0+(t 5).low)/10 = (t 5).high := hI.2.2.2
    simpa only [til,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv] using hx.symm
  have ha6 : a 6 = 8 := by
    simpa only [emit,i.1,if_true,ha5,i.2.1,tih,Nat.reduceAdd,Nat.reduceMod]
      using (he 5 (by decide) (by decide)).symm
  have ha7 : a 7 = 17 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,ha6,
      Nat.reduceAdd,Nat.reduceMod]
      using (he 6 (by decide) (by decide)).symm
  have hg := terminal_three_inputs_public
    (s 7) (s 8) (s 9) (t 7) (t 8) (t 9) (a 7) (a 8) (a 9) (a 10)
    (ht 7 (by decide) (by decide)) (ht 8 (by decide) (by decide))
    (ht 9 (by decide) (by decide))
    (he 7 (by decide) (by decide)) (he 8 (by decide) (by decide))
    (he 9 (by decide) (by decide)) g f e hbinary
  omega


#print axioms complementary_even_R_terminal_impossible
#print axioms complementary_even_P_terminal_impossible
end Direct196Overflow.AZeroComplementaryCenter
