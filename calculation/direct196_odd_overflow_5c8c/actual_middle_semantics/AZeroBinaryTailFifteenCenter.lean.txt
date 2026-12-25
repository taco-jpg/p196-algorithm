import P196.Direct196Overflow.AZeroBinaryTailTwoColumn

/-!
Centre constraints for the saved L15 family.
The even R case uses the same R terminal centre as the next P input.
The odd R case uses the last original P column and its same emitted L centre.
These are local terminal exclusions, not exclusion of an interior family.
-/
namespace Direct196Overflow.AZeroBinaryTailFifteenCenter
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailForcing
open Direct196Overflow.AZeroBinaryTailTwoColumn
set_option autoImplicit false
set_option Elab.async false

/-- The saved R/P ports cannot close at an even R centre. -/
theorem fifteen_even_R_terminal_impossible
    (s : Nat → State) (hp : FifteenFamily s)
    (hR : Terminal (s 0) none)
    (hP : Terminal (s 1) (terminalCenter (s 0) none)) : False := by
  have hr := hp.1
  have hp1 := hp.2.1
  have hmeet : (s 0).low = (s 0).high := hR.2
  have hd : (s 0).delay.toNat = 5 := by
    rcases hr.2 with h | h | h
    · exact h.2.2
    · have hl := h.1
      have hh := h.2.1
      omega
    · exact h.2.2
  have hc : terminalCenter (s 0) none = some 10 := by
    simp only [terminalCenter,hr.1,Nat.one_ne_zero,if_false,hd,Nat.reduceMul]
  rw [hc] at hP
  have hq : (10 + (s 1).low) / 10 = (s 1).high := hP.2.2.2
  have hbad : (1 : Nat) = 0 := by
    simpa only [hp1.2.1,hp1.2.2.1,Nat.reduceAdd,Nat.reduceDiv] using hq
  omega

/-- At an odd R centre, the next P row has one final ordinary half-column.
If that P column closes its even word, its actual emitted L centre is
incompatible with the same L15 tail. No independent centre is substituted. -/
theorem fifteen_even_P_terminal_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : FifteenFamily s) (hbinary : a 10 = 0 ∨ a 10 = 11)
    (hP : Terminal (t 1) none)
    (hL : Terminal (t 2) (terminalCenter (t 1) none)) : False := by
  have p := hp.2.1
  have l := hp.2.2.1
  have k := hp.2.2.2.1
  have j := hp.2.2.2.2.1
  have i := hp.2.2.2.2.2.1
  have h := hp.2.2.2.2.2.2.1
  have g := hp.2.2.2.2.2.2.2.1
  have f := hp.2.2.2.2.2.2.2.2.1
  have e := hp.2.2.2.2.2.2.2.2.2
  have ha2 : a 2 = 15 := by
    have hx := binary_tail_double_high_forces_fifteen
      (fun r => s (r+2)) (fun r => t (r+2)) (fun r => a (r+2))
      (by intro r hr; exact ht (r+2) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
          using he (r+2) (by omega) (by omega))
      l k j i h g f e (by simpa only [Nat.reduceAdd] using hbinary)
    simpa only [Nat.reduceAdd] using hx
  have ha1 : a 1 = 5 := by
    have hquot : (a 1 + (t 1).high) / 10 = 0 :=
      (ht 1 (by decide) (by decide)).2.2.2.1.trans p.2.2.1
    have hlt : a 1 < 10 := by omega
    have hpe : a 2 = (a 1 + 1) % 10 + 9 := by
      simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.1,
        p.2.2.2,Nat.reduceAdd] using (he 1 (by decide) (by decide)).symm
    have hm := Nat.mod_add_div (a 1 + 1) 10
    omega
  have tpg : (t 1).overflow = 1 := by
    have hx := congrArg State.overflow (ht 1 (by decide) (by decide)).2.2.2.2
    simpa only [nextState,p.1] using hx
  have tpl : (t 1).low = 0 := by
    have hx := congrArg State.low (ht 1 (by decide) (by decide)).2.2.2.2
    simpa only [nextState,ha1,p.2.1,Nat.reduceAdd,Nat.reduceDiv] using hx
  have tph : (t 1).high = 0 := by
    have hx : (t 1).low = (t 1).high := hP.2
    omega
  have tpd : (t 1).delay.toNat = 5 := by
    have hx := congrArg (fun z : State => z.delay.toNat)
      (ht 1 (by decide) (by decide)).2.2.2.2
    simpa [nextState,p.1,ha1,tph] using hx
  have hcenter : terminalCenter (t 1) none = some 10 := by
    simp only [terminalCenter,tpg,Nat.one_ne_zero,if_false,tpd,Nat.reduceMul]
  rw [hcenter] at hL
  have tll : (t 2).low = 1 := by
    have hx := congrArg State.low (ht 2 (by decide) (by decide)).2.2.2.2
    simpa only [nextState,ha2,l.2.1,Nat.add_zero,Nat.reduceDiv] using hx
  have tlh : (t 2).high = 1 := by
    have hx : (10 + (t 2).low) / 10 = (t 2).high := hL.2.2.2
    have hy : (1 : Nat) = (t 2).high := by
      simpa only [tll,Nat.reduceAdd,Nat.reduceDiv] using hx
    exact hy.symm
  have ha3 : a 3 = 11 := by
    simpa only [emit,l.1,if_true,ha2,l.2.1,tlh,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using (he 2 (by decide) (by decide)).symm
  have hb3 : (t 3).high ≤ 1 := (ht 3 (by decide) (by decide)).2.2.1
  have hm3 : (11 + (t 3).high) % 10 = 1 + (t 3).high := by omega
  have ha4 : a 4 = 2 + (t 3).high := by
    have hx : a 4 = 1 + (11 + (t 3).high) % 10 := by
      simpa only [emit,k.1,if_true,ha3,k.2.1,Nat.add_zero,
        Nat.reduceMod,Nat.reduceAdd] using (he 3 (by decide) (by decide)).symm
    rw [hm3] at hx
    omega
  have h4lo : 2 ≤ a 4 := by omega
  have h4hi : a 4 ≤ 3 := by omega
  have hb4 : (t 4).high ≤ 1 := (ht 4 (by decide) (by decide)).2.2.1
  have hm40 : (a 4 + 1) % 10 = a 4 + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hm41 : (a 4 + (t 4).high) % 10 = a 4 + (t 4).high :=
    Nat.mod_eq_of_lt (by omega)
  have ha5 : a 5 = 2 * a 4 + 1 + (t 4).high := by
    have hx : a 5 = (a 4 + 1) % 10 + (a 4 + (t 4).high) % 10 := by
      simpa only [emit,j.1,if_true,j.2.1,Nat.reduceAdd]
        using (he 4 (by decide) (by decide)).symm
    rw [hm40,hm41] at hx
    omega
  have h5lo : 5 ≤ a 5 := by omega
  have hq5 : (a 5 + (t 5).high) / 10 = 0 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2
  have hm50 : a 5 % 10 = a 5 := Nat.mod_eq_of_lt (by omega)
  have hm51 : (a 5 + (t 5).high) % 10 = a 5 + (t 5).high :=
    Nat.mod_eq_of_lt (by omega)
  have ha6 : a 6 = 2 * a 5 + (t 5).high := by
    have hx : a 6 = a 5 % 10 + (a 5 + (t 5).high) % 10 := by
      simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,Nat.reduceAdd]
        using (he 5 (by decide) (by decide)).symm
    rw [hm50,hm51] at hx
    omega
  have hq6 : (a 6 + (t 6).high) / 10 = 0 :=
    (ht 6 (by decide) (by decide)).2.2.2.1.trans h.2.2.1
  omega

#print axioms fifteen_even_R_terminal_impossible
#print axioms fifteen_even_P_terminal_impossible
end Direct196Overflow.AZeroBinaryTailFifteenCenter
