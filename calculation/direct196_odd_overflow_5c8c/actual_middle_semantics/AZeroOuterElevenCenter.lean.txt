import P196.Direct196Overflow.AZeroBinaryTailForcing

/-!
SAME-centre exclusions for the saved outer11/eta1 family.
The odd-R case retains one original G continuation and the terminalExtra
produced by the SAME H row. Interior occurrences remain unresolved.
-/
namespace Direct196Overflow.AZeroOuterElevenCenter
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailForcing
set_option autoImplicit false
set_option Elab.async false

/-- A common envelope of the five saved outer11/eta1 states. -/
def OuterFamily (s : Nat → State) : Prop :=
  ((s 0).overflow = 1 ∧
    (((s 0).low = 0 ∧ (s 0).high = 0 ∧ (s 0).delay.toNat = 2) ∨
     ((s 0).low = 0 ∧ (s 0).high = 1 ∧ (s 0).delay.toNat = 3) ∨
     ((s 0).low = 1 ∧ (s 0).high = 0 ∧ (s 0).delay.toNat = 1) ∨
     ((s 0).low = 1 ∧ (s 0).high = 1 ∧ (s 0).delay.toNat = 2))) ∧
  ((s 1).overflow = 1 ∧ (s 1).low = 0 ∧ (s 1).high ≤ 1 ∧
    (s 1).delay.toNat = 8+(s 1).high) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 1 ∧ (s 6).high = 1 ∧
    (s 6).delay.toNat = 9) ∧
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

private theorem forced_L
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : OuterFamily s) (hbinary : a 10 = 0 ∨ a 10 = 11) :
    a 2 = 11 := by
  have l := hp.2.2.1
  have k := hp.2.2.2.1
  have j := hp.2.2.2.2.1
  have i := hp.2.2.2.2.2.1
  have h := hp.2.2.2.2.2.2.1
  have g := hp.2.2.2.2.2.2.2.1
  have f := hp.2.2.2.2.2.2.2.2.1
  have e := hp.2.2.2.2.2.2.2.2.2
  have hx := binary_tail_outer_one_one_forces_ten_add_eta
    (fun r => s (r+2)) (fun r => t (r+2)) (fun r => a (r+2)) 1 (by decide)
    (by intro r hr; exact ht (r+2) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+2) (by omega) (by omega))
    l k j i h g f e (by simpa only [Nat.reduceAdd] using hbinary)
  simpa only [Nat.reduceAdd] using hx

private theorem P_terminal_delay
    (p t : State) (q : Nat)
    (ht : Transition p q t)
    (hp : p.overflow = 1 ∧ p.low = 0 ∧ p.high ≤ 1 ∧
      p.delay.toNat = 8+p.high)
    (he : emit p q t.high = 11)
    (hT : Terminal t none) : t.delay.toNat = 3 := by
  have hq := ht.1
  have hh := ht.2.2.1
  have hquot := ht.2.2.2.1
  have hl : t.low = q/10 := by
    simpa only [hp.2.1,Nat.add_zero] using next_low p t q ht
  have hmeet : t.low = t.high := hT.2
  have hbit := hp.2.2.1
  have hem : q%10+(8+p.high) = 11 := by
    simpa only [emit,hp.1,Nat.one_ne_zero,if_false,hp.2.1,
      Nat.add_zero,hp.2.2.2] using he
  have hm := Nat.mod_add_div q 10
  have hm' := Nat.mod_add_div (q+t.high) 10
  have hr : (q+t.high)%10 = 3 := by omega
  have hx := congrArg (fun z : State => z.delay.toNat) ht.2.2.2.2
  simpa [nextState,hp.1,hr] using hx

private theorem G_fourteen_next_high_zero
    (g f e g' f' e' : State) (b c d : Nat)
    (hgt : Transition g 14 g') (_hft : Transition f b f')
    (het : Transition e c e')
    (hge : emit g 14 g'.high = b)
    (hfe : emit f b f'.high = c)
    (hee : emit e c e'.high = d)
    (hg : g.overflow = 0 ∧ g.low = 1 ∧ g.high = 1)
    (hf : f.overflow = 1 ∧ f.low = 1 ∧ f.high = 1 ∧ f.delay.toNat = 0)
    (he : e.overflow = 0 ∧ e.low = 0 ∧ e.high = 0)
    (hd : d = 0 ∨ d = 11) : g'.high = 0 := by
  have hb := hgt.2.2.1
  have hcases : g'.high = 0 ∨ g'.high = 1 := by omega
  rcases hcases with hz | hone
  · exact hz
  · have hbf : b = 10 := by
      simpa only [emit,hg.1,if_true,hg.2.1,hone,Nat.reduceAdd,Nat.reduceMod]
        using hge.symm
    have hce : c = 1 := by
      simpa only [emit,hf.1,Nat.one_ne_zero,if_false,hf.2.1,hf.2.2.2,
        hbf,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hfe.symm
    have hh := het.2.2.1
    have hsmall : 1+e'.high < 10 := by omega
    have hd' : d = 2+e'.high := by
      simpa only [emit,he.1,if_true,he.2.1,hce,Nat.add_zero,Nat.reduceMod,
        Nat.mod_eq_of_lt hsmall,← Nat.add_assoc,Nat.reduceAdd] using hee.symm
    omega

/-- Even R supplies P4, which forces L12 instead of the binary-tail L11. -/
theorem outer_eleven_even_R_terminal_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : OuterFamily s) (hbinary : a 10 = 0 ∨ a 10 = 11)
    (hR : Terminal (s 0) none)
    (hRP : terminalCenter (s 0) none = some (a 1)) : False := by
  have ha2 := forced_L s t a ht he hp hbinary
  have hr := hp.1
  have p := hp.2.1
  have hmeet : (s 0).low = (s 0).high := hR.2
  have hd : (s 0).delay.toNat = 2 := by
    rcases hr.2 with h | h | h | h
    · exact h.2.2
    · have hl := h.1
      have hh := h.2.1
      omega
    · have hl := h.1
      have hh := h.2.1
      omega
    · exact h.2.2
  have hc : terminalCenter (s 0) none = some 4 := by
    simp only [terminalCenter,hr.1,Nat.one_ne_zero,if_false,hd,Nat.reduceMul]
  rw [hc] at hRP
  have ha1 : a 1 = 4 := (Option.some.inj hRP).symm
  have hbound := (ht 1 (by decide) (by decide)).2.2.1
  have hquot := (ht 1 (by decide) (by decide)).2.2.2.1
  have ph : (s 1).high = 0 := by omega
  have pd : (s 1).delay.toNat = 8 := by
    have hx := p.2.2.2
    omega
  have hbad : a 2 = 12 := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.1,pd,ha1,
      Nat.reduceAdd,Nat.reduceMod] using (he 1 (by decide) (by decide)).symm
  omega

/-- At even P, the SAME H extra column is10 while the next G high carry is0. -/
theorem outer_eleven_even_P_terminal_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : OuterFamily s) (hbinary : a 10 = 0 ∨ a 10 = 11)
    (hP : Terminal (t 1) none)
    (hL : Terminal (t 2) (terminalCenter (t 1) none))
    (hK : Terminal (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none)))
    (hJ : Terminal (t 4)
      (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none))))
    (hI : Terminal (t 5)
      (terminalCenter (t 4) (terminalCenter (t 3)
        (terminalCenter (t 2) (terminalCenter (t 1) none)))))
    (hH : Terminal (t 6) (terminalCenter (t 5) (terminalCenter (t 4) (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none))))))
    (z : Nat) (u : State) (hG : Transition (t 7) z u)
    (hHG : terminalExtra (t 6) (terminalCenter (t 5) (terminalCenter (t 4) (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none))))) = some z) : False := by
  have ha2 := forced_L s t a ht he hp hbinary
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
  have tpd : (t 1).delay.toNat = 3 := by
    apply P_terminal_delay (s 1) (t 1) (a 1) (ht 1 (by decide) (by decide)) p
    · simpa only [Nat.reduceAdd,ha2] using he 1 (by decide) (by decide)
    · exact hP
  have hcL : terminalCenter (t 1) none = some 6 := by
    simp only [terminalCenter,tpg,Nat.one_ne_zero,if_false,tpd,Nat.reduceMul]
  rw [hcL] at hL
  have tll : (t 2).low = 1 := by
    simpa only [ha2,l.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))
  have tlh : (t 2).high = 0 := by
    have hx : (6+(t 2).low)/10 = (t 2).high := hL.2.2.2
    simpa only [tll,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv] using hx.symm
  have tlg : (t 2).overflow = 0 :=
    (next_overflow (s 2) (t 2) (a 2) (ht 2 (by decide) (by decide))).trans l.1
  have ha3 : a 3 = 3 := by
    simpa only [emit,l.1,if_true,ha2,l.2.1,tlh,Nat.reduceAdd,Nat.reduceMod]
      using (he 2 (by decide) (by decide)).symm
  have hcK : terminalCenter (t 2) (terminalCenter (t 1) none) = some 14 := by
    rw [hcL]
    simp [terminalCenter,tlg,tll]
  rw [hcK] at hK
  have tkl : (t 3).low = 0 := by
    simpa only [ha3,k.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))
  have tkh : (t 3).high = 1 := by
    have hx : (14+(t 3).low)/10 = (t 3).high := hK.2.2.2
    simpa only [tkl,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv] using hx.symm
  have tkg : (t 3).overflow = 0 :=
    (next_overflow (s 3) (t 3) (a 3) (ht 3 (by decide) (by decide))).trans k.1
  have ha4 : a 4 = 8 := by
    simpa only [emit,k.1,if_true,ha3,k.2.1,tkh,Nat.reduceAdd,Nat.reduceMod]
      using (he 3 (by decide) (by decide)).symm
  have hcJ : terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none)) = some 8 := by
    rw [hcK]
    simp [terminalCenter,tkg,tkl]
  rw [hcJ] at hJ
  have tjl : (t 4).low = 0 := by
    simpa only [ha4,j.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))
  have tjh : (t 4).high = 0 := by
    have hx : (8+(t 4).low)/10 = (t 4).high := hJ.2.2.2
    simpa only [tjl,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv] using hx.symm
  have tjg : (t 4).overflow = 0 :=
    (next_overflow (s 4) (t 4) (a 4) (ht 4 (by decide) (by decide))).trans j.1
  have ha5 : a 5 = 16 := by
    simpa only [emit,j.1,if_true,ha4,j.2.1,tjh,Nat.reduceAdd,Nat.reduceMod]
      using (he 4 (by decide) (by decide)).symm
  have hcI : terminalCenter (t 4) (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none))) = some 16 := by
    rw [hcJ]
    simp [terminalCenter,tjg,tjl]
  rw [hcI] at hI
  have til : (t 5).low = 1 := by
    simpa only [ha5,i.2.1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))
  have tih : (t 5).high = 1 := by
    have hx : (16+(t 5).low)/10 = (t 5).high := hI.2.2.2
    simpa only [til,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv] using hx.symm
  have tig : (t 5).overflow = 0 :=
    (next_overflow (s 5) (t 5) (a 5) (ht 5 (by decide) (by decide))).trans i.1
  have ha6 : a 6 = 14 := by
    simpa only [emit,i.1,if_true,ha5,i.2.1,tih,Nat.reduceAdd,Nat.reduceMod]
      using (he 5 (by decide) (by decide)).symm
  have hcH : terminalCenter (t 5) (terminalCenter (t 4) (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none)))) = some 14 := by
    rw [hcI]
    simp [terminalCenter,tig,til]
  rw [hcH] at hH
  have thl : (t 6).low = 1 := by
    simpa only [ha6,h.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))
  have thh : (t 6).high = 1 := by
    have hx : (14+(t 6).low)/10 = (t 6).high := hH.2.2.2
    simpa only [thl,Nat.reduceAdd,Nat.reduceDiv] using hx.symm
  have thg : (t 6).overflow = 1 :=
    (next_overflow (s 6) (t 6) (a 6) (ht 6 (by decide) (by decide))).trans h.1
  have thd : (t 6).delay.toNat = 5 := by
    have hx := congrArg (fun v : State => v.delay.toNat)
      (ht 6 (by decide) (by decide)).2.2.2.2
    simpa [nextState,h.1,ha6,thh] using hx
  have ha7 : a 7 = 14 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,ha6,
      Nat.reduceAdd,Nat.reduceMod]
      using (he 6 (by decide) (by decide)).symm
  have tgh : (t 7).high = 0 :=
    G_fourteen_next_high_zero
      (s 7) (s 8) (s 9) (t 7) (t 8) (t 9) (a 8) (a 9) (a 10)
      (by simpa only [ha7] using ht 7 (by decide) (by decide))
      (ht 8 (by decide) (by decide)) (ht 9 (by decide) (by decide))
      (by simpa only [ha7,Nat.reduceAdd] using he 7 (by decide) (by decide))
      (he 8 (by decide) (by decide)) (he 9 (by decide) (by decide)) g f e hbinary
  have hextra : terminalExtra (t 6) (terminalCenter (t 5) (terminalCenter (t 4) (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none))))) = some 10 := by
    rw [hcH]
    simp [terminalExtra,thg,thl,thd]
  rw [hextra] at hHG
  have hz : z = 10 := (Option.some.inj hHG).symm
  have hq := hG.2.2.2.1
  rw [hz,tgh] at hq
  omega

#print axioms outer_eleven_even_R_terminal_impossible
#print axioms outer_eleven_even_P_terminal_impossible
end Direct196Overflow.AZeroOuterElevenCenter
