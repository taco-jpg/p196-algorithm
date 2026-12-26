import P196.Direct196Overflow.AZeroNineBalance

/-!
One original H/G/F/E column with H balance seven and the G00/F-growing/E01
suffix. The three scalar suffix helpers are extracted unchanged from the
reviewed Reset/G7 proof. The accepted bounded-output balance identity
supplies the H input and next balance. No upper-row or physical-row claim
is made.
-/
namespace Direct196Overflow.AZeroBalanceSevenZeroTail
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

private theorem next_low (s t : State) (q : Nat) (ht : Transition s q t) :
    t.low = (q+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_growth (s t : State) (q : Nat) (ht : Transition s q t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  change t.delay.toNat =
    (if s.overflow = 0 then (-1 : Int)
     else Int.ofNat ((q+t.high)%10)).toNat at hx
  rw [hg] at hx
  change t.delay.toNat = (q+t.high)%10 at hx
  exact hx

private theorem n00 (q b z : Nat) (_hq : (q+b)/10 = 0)
    (he : q%10+(q+b)%10 = z) : 2*q+b = z := by
  have hq0 : q < 10 := by omega
  have hqb : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hqb] at he
  omega

private theorem n01 (q b z : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1)
    (hquot : (q+b)/10 = 1) (he : q%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 1 ∧ z = 9) ∨ 2*q+b = z+20 := by
  by_cases h9 : q = 9
  · have b1 : b = 1 := by omega
    have z9 : z = 9 := by
      simpa only [h9,b1,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using he.symm
    exact Or.inl ⟨h9,b1,z9⟩
  · have hd : q/10 = 1 := by omega
    have hm0 := Nat.mod_add_div q 10
    have hm1 := Nat.mod_add_div (q+b) 10
    rw [hd] at hm0
    rw [hquot] at hm1
    exact Or.inr (by omega)

private theorem growing_balance (s t : State) (q B y : Nat)
    (ht : Transition s q t) (he : emit s q t.high = y)
    (hg : s.overflow = 1) (hl : s.low ≤ 1)
    (hb : s.delay.toNat+s.low = B+s.high) (hBy : B ≤ y) (hyB : y ≤ B+9) :
    q+B = y+9*s.high ∧ t.low = s.high ∧
      t.delay.toNat+t.low+B = y+t.high := by
  have hem : (q+s.low)%10+s.delay.toNat = y := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he
  have hx := bounded_output_balance q t.high s.low s.high s.delay.toNat B y
    ht.1 ht.2.2.1 hl ht.2.2.2.1 hb hem hBy hyB
  have hm := Nat.mod_add_div (q+s.low) 10
  rw [hx.1] at hm
  refine ⟨by omega,(next_low s t q ht).trans hx.1,?_⟩
  rw [next_delay s t q ht hg,next_low s t q ht]
  exact hx.2

private theorem reset_seven_high_E_tail
    (g f e d bg bf be phi : Nat)
    (_hf : f ≤ 18) (he : e ≤ 18) (_hbg : bg ≤ 1)
    (_hbf : bf ≤ 1) (hbe : be ≤ 1) (_hphi : phi ≤ 1)
    (gq : (g+bg)/10 = 0) (_fq : (f+bf)/10 = phi)
    (eqn : (e+be)/10 = 1)
    (ge : g%10+(g+bg)%10 = f)
    (_fe : (f+1)%10+(4+phi) = e)
    (ee : e%10+(e+be)%10 = d) (db : d = 0 ∨ d = 11) :
    (phi = 0 ∧ g = 2 ∧ f = 5 ∧ e = 10 ∧ d = 0 ∧ bg = 1 ∧ be = 0) ∨
    (phi = 1 ∧ g = 7 ∧ f = 14 ∧ e = 10 ∧ d = 0 ∧ bg = 0 ∧ be = 0) := by
  have en := n01 e be d he hbe eqn ee
  have fm := Nat.mod_lt (f+1) (show 0 < 10 by decide)
  have ev : e = 10 ∧ d = 0 ∧ be = 0 := by
    rcases en with exceptional | ordinary <;> rcases db with zero | eleven <;> omega
  have gn := n00 g bg f gq ge
  have fd : (f+1)/10 = 0 ∨ (f+1)/10 = 1 := by omega
  have decom := Nat.mod_add_div (f+1) 10
  have ph : phi = 0 ∨ phi = 1 := by omega
  rcases ph with zero | one <;> rcases fd with lower | upper <;> omega

/-- A single SAME original four-row column gives the exact G7 suffix
and transports H balance seven to balance zero. -/
theorem balance_seven_zero_tail_step
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (hh : (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
      (s 0).delay.toNat+(s 0).low = 7+(s 0).high)
    (hg : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 0)
    (hf : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).delay.toNat = 4+(s 2).high)
    (hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (hb : a 4 = 0 ∨ a 4 = 11) :
    a 1 = 7 ∧ a 2 = 14 ∧ a 3 = 10 ∧ a 4 = 0 ∧
    (s 2).high = 1 ∧ a 0 = 9*(s 0).high ∧
    ((t 0).overflow = 1 ∧ (t 0).low = (s 0).high ∧
      (t 0).high ≤ 1 ∧
      (t 0).delay.toNat+(t 0).low = (t 0).high) ∧
    ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 0) ∧
    ((t 2).overflow = 1 ∧ (t 2).low = 1 ∧ (t 2).high ≤ 1 ∧
      (t 2).delay.toNat = 4+(t 2).high) ∧
    ((t 3).overflow = 0 ∧ (t 3).low = 1 ∧ (t 3).high = 0) := by
  have fbit : (s 2).high ≤ 1 := by
    have cap := (ht 2 (by decide)).1
    have bit := (ht 2 (by decide)).2.2.1
    have quot := (ht 2 (by decide)).2.2.2.1
    omega
  have cases := reset_seven_high_E_tail
    (a 1) (a 2) (a 3) (a 4) (t 1).high (t 2).high (t 3).high (s 2).high
    (ht 2 (by decide)).1 (ht 3 (by decide)).1
    (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    (ht 3 (by decide)).2.2.1 fbit
    ((ht 1 (by decide)).2.2.2.1.trans hg.2.2)
    (ht 2 (by decide)).2.2.2.1
    ((ht 3 (by decide)).2.2.2.1.trans hE.2.2)
    (by simpa only [emit,hg.1,if_true,hg.2.1,Nat.add_zero] using
      he 1 (by decide))
    (by simpa only [emit,hf.1,Nat.one_ne_zero,if_false,hf.2.1,hf.2.2] using
      he 2 (by decide))
    (by simpa only [emit,hE.1,if_true,hE.2.1,Nat.add_zero] using
      he 3 (by decide)) hb
  have hem : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,hh.1,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have delayLower : 6 ≤ (s 0).delay.toNat := by
    have low := hh.2.1
    have balance := hh.2.2.2
    omega
  rcases cases with two | seven
  · have gTwo := two.2.1
    omega
  · obtain ⟨oldF,ag,af,ae,ad,nextG,nextE⟩ := seven
    have hbalance := growing_balance (s 0) (t 0) (a 0) 7 7
      (ht 0 (by decide)) ((he 0 (by decide)).trans ag)
      hh.1 hh.2.1 hh.2.2.2 (by decide) (by decide)
    have ah : a 0 = 9*(s 0).high := by
      have input := hbalance.1
      omega
    have hn : (t 0).overflow = 1 ∧ (t 0).low = (s 0).high ∧
        (t 0).high ≤ 1 ∧
        (t 0).delay.toNat+(t 0).low = (t 0).high := by
      refine ⟨(next_growth (s 0) (t 0) (a 0) (ht 0 (by decide))).trans hh.1,
        hbalance.2.1,(ht 0 (by decide)).2.2.1,?_⟩
      have balance := hbalance.2.2
      omega
    have gn : (t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 0 := by
      refine ⟨(next_growth (s 1) (t 1) (a 1) (ht 1 (by decide))).trans hg.1,
        ?_,nextG⟩
      simpa only [ag,hg.2.1,Nat.reduceAdd,Nat.reduceDiv] using
        next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
    have fn : (t 2).overflow = 1 ∧ (t 2).low = 1 ∧ (t 2).high ≤ 1 ∧
        (t 2).delay.toNat = 4+(t 2).high := by
      refine ⟨(next_growth (s 2) (t 2) (a 2) (ht 2 (by decide))).trans hf.1,
        ?_,(ht 2 (by decide)).2.2.1,?_⟩
      · simpa only [af,hf.2.1,Nat.reduceAdd,Nat.reduceDiv] using
          next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
      · have bit := (ht 2 (by decide)).2.2.1
        have hm : (14+(t 2).high)%10 = 4+(t 2).high := by omega
        simpa only [af,hm] using
          next_delay (s 2) (t 2) (a 2) (ht 2 (by decide)) hf.1
    have en : (t 3).overflow = 0 ∧ (t 3).low = 1 ∧ (t 3).high = 0 := by
      refine ⟨(next_growth (s 3) (t 3) (a 3) (ht 3 (by decide))).trans hE.1,
        ?_,nextE⟩
      simpa only [ae,hE.2.1,Nat.reduceAdd,Nat.reduceDiv] using
        next_low (s 3) (t 3) (a 3) (ht 3 (by decide))
    exact ⟨ag,af,ae,ad,oldF,ah,hn,gn,fn,en⟩

#print axioms Direct196Overflow.AZeroBalanceSevenZeroTail.balance_seven_zero_tail_step

private theorem n10 (q b z : Nat) (_hb : b ≤ 1)
    (_hquot : (q+b)/10 = 0) (he : (q+1)%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 0 ∧ z = 9) ∨ 2*q+1+b = z := by
  by_cases h9 : q = 9
  · have b0 : b = 0 := by omega
    have z9 : z = 9 := by
      simpa only [h9,b0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
        using he.symm
    exact Or.inl ⟨h9,b0,z9⟩
  · have hq0 : q+1 < 10 := by omega
    have hqb : q+b < 10 := by omega
    rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hqb] at he
    exact Or.inr (by omega)

private theorem reset_seven_low_E_tail
    (g f e d bg bf be phi : Nat)
    (_hf : f ≤ 18) (_hbg : bg ≤ 1)
    (_hbf : bf ≤ 1) (hbe : be ≤ 1) (_hphi : phi ≤ 1)
    (gq : (g+bg)/10 = 0) (_fq : (f+bf)/10 = phi)
    (eqn : (e+be)/10 = 0)
    (ge : g%10+(g+bg)%10 = f)
    (_fe : (f+1)%10+(4+phi) = e)
    (ee : (e+1)%10+(e+be)%10 = d) (db : d = 0 ∨ d = 11) :
    (phi = 0 ∧ g = 0 ∧ f = 0 ∧ e = 5 ∧ d = 11 ∧ bg = 0 ∧ be = 0) ∨
    (phi = 1 ∧ g = 4 ∧ f = 9 ∧ e = 5 ∧ d = 11 ∧ bg = 1 ∧ bf = 1 ∧ be = 0) := by
  have en := n10 e be d hbe eqn ee
  have ev : e = 5 ∧ d = 11 ∧ be = 0 := by
    rcases en with exceptional | ordinary <;> rcases db with zero | eleven <;> omega
  have gn := n00 g bg f gq ge
  have fd : (f+1)/10 = 0 ∨ (f+1)/10 = 1 := by omega
  have decom := Nat.mod_add_div (f+1) 10
  have ph : phi = 0 ∨ phi = 1 := by omega
  rcases ph with zero | one <;> rcases fd with lower | upper <;> omega

/-- The same original four-row E10 suffix retains both G0 and G4 arms. -/
theorem zero_balance_low_E_tail_step
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (hh : (s 0).overflow = 1 ∧ (s 0).low = 0 ∧ (s 0).high ≤ 1 ∧
      (s 0).delay.toNat+(s 0).low = (s 0).high)
    (hg : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 0)
    (hf : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).delay.toNat = 4+(s 2).high)
    (hE : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (hb : a 4 = 0 ∨ a 4 = 11) :
    a 3 = 5 ∧ a 4 = 11 ∧ a 0 = a 1+9*(s 0).high ∧
    ((t 0).overflow = 1 ∧ (t 0).low = (s 0).high ∧ (t 0).high ≤ 1 ∧
      (t 0).delay.toNat+(t 0).low = a 1+(t 0).high) ∧
    ((t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 0) ∧
    (((s 2).high = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧
      (s 0).high = 0 ∧ a 0 = 0 ∧
      ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 0) ∧
      ((t 2).overflow = 1 ∧ (t 2).low = 0 ∧ (t 2).high ≤ 1 ∧
        (t 2).delay.toNat = (t 2).high)) ∨
     ((s 2).high = 1 ∧ a 1 = 4 ∧ a 2 = 9 ∧
      ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 1) ∧
      ((t 2).overflow = 1 ∧ (t 2).low = 1 ∧ (t 2).high = 1 ∧
        (t 2).delay.toNat = 0))) := by
  have fbit : (s 2).high ≤ 1 := by
    have cap := (ht 2 (by decide)).1
    have bit := (ht 2 (by decide)).2.2.1
    have quot := (ht 2 (by decide)).2.2.2.1
    omega
  have cases := reset_seven_low_E_tail
    (a 1) (a 2) (a 3) (a 4) (t 1).high (t 2).high (t 3).high (s 2).high
    (ht 2 (by decide)).1
    (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    (ht 3 (by decide)).2.2.1 fbit
    ((ht 1 (by decide)).2.2.2.1.trans hg.2.2)
    (ht 2 (by decide)).2.2.2.1
    ((ht 3 (by decide)).2.2.2.1.trans hE.2.2)
    (by simpa only [emit,hg.1,if_true,hg.2.1,Nat.add_zero] using
      he 1 (by decide))
    (by simpa only [emit,hf.1,Nat.one_ne_zero,if_false,hf.2.1,hf.2.2] using
      he 2 (by decide))
    (by simpa only [emit,hE.1,if_true,hE.2.1] using
      he 3 (by decide)) hb
  have gCases : a 1 = 0 ∨ a 1 = 4 := by
    rcases cases with zero | four
    · exact Or.inl zero.2.1
    · exact Or.inr four.2.1
  have eCase : a 3 = 5 ∧ a 4 = 11 ∧ (t 3).high = 0 := by
    rcases cases with ⟨_fh,_ag,_af,ae,ad,_bg,be⟩ |
      ⟨_fh,_ag,_af,ae,ad,_bg,_bf,be⟩
    · exact ⟨ae,ad,be⟩
    · exact ⟨ae,ad,be⟩
  have hbalance := growing_balance (s 0) (t 0) (a 0) 0 (a 1)
    (ht 0 (by decide)) (he 0 (by decide))
    hh.1 (by have low := hh.2.1; omega)
    (by simpa only [Nat.zero_add] using hh.2.2.2)
    (Nat.zero_le _) (by rcases gCases with zero | four <;> omega)
  have ah : a 0 = a 1+9*(s 0).high := by
    simpa only [Nat.add_zero] using hbalance.1
  have hn : (t 0).overflow = 1 ∧ (t 0).low = (s 0).high ∧ (t 0).high ≤ 1 ∧
      (t 0).delay.toNat+(t 0).low = a 1+(t 0).high := by
    refine ⟨(next_growth (s 0) (t 0) (a 0) (ht 0 (by decide))).trans hh.1,
      hbalance.2.1,(ht 0 (by decide)).2.2.1,?_⟩
    simpa only [Nat.add_zero] using hbalance.2.2
  have en : (t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 0 := by
    refine ⟨(next_growth (s 3) (t 3) (a 3) (ht 3 (by decide))).trans hE.1,
      ?_,eCase.2.2⟩
    simpa only [eCase.1,hE.2.1,Nat.reduceAdd,Nat.reduceDiv] using
      next_low (s 3) (t 3) (a 3) (ht 3 (by decide))
  refine ⟨eCase.1,eCase.2.1,ah,hn,en,?_⟩
  rcases cases with zero | four
  · obtain ⟨oldF,ag,af,_ae,_ad,nextG,_nextE⟩ := zero
    have hem : a 0%10+(s 0).delay.toNat = a 1 := by
      simpa only [emit,hh.1,Nat.one_ne_zero,if_false,hh.2.1,Nat.add_zero]
        using he 0 (by decide)
    have hzero : (s 0).high = 0 := by
      have balance := hh.2.2.2
      have low := hh.2.1
      omega
    have inputZero : a 0 = 0 := by omega
    have gn : (t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 0 := by
      refine ⟨(next_growth (s 1) (t 1) (a 1) (ht 1 (by decide))).trans hg.1,
        ?_,nextG⟩
      simpa only [ag,hg.2.1,Nat.reduceAdd,Nat.reduceDiv] using
        next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
    have fn : (t 2).overflow = 1 ∧ (t 2).low = 0 ∧ (t 2).high ≤ 1 ∧
        (t 2).delay.toNat = (t 2).high := by
      refine ⟨(next_growth (s 2) (t 2) (a 2) (ht 2 (by decide))).trans hf.1,
        ?_,(ht 2 (by decide)).2.2.1,?_⟩
      · simpa only [af,hf.2.1,Nat.reduceAdd,Nat.reduceDiv] using
          next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
      · have lt : (t 2).high < 10 := by
          have bit := (ht 2 (by decide)).2.2.1
          omega
        simpa only [af,Nat.zero_add,Nat.mod_eq_of_lt lt] using
          next_delay (s 2) (t 2) (a 2) (ht 2 (by decide)) hf.1
    exact Or.inl ⟨oldF,ag,af,hzero,inputZero,gn,fn⟩
  · obtain ⟨oldF,ag,af,_ae,_ad,nextG,nextF,_nextE⟩ := four
    have gn : (t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 1 := by
      refine ⟨(next_growth (s 1) (t 1) (a 1) (ht 1 (by decide))).trans hg.1,
        ?_,nextG⟩
      simpa only [ag,hg.2.1,Nat.reduceAdd,Nat.reduceDiv] using
        next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
    have fn : (t 2).overflow = 1 ∧ (t 2).low = 1 ∧ (t 2).high = 1 ∧
        (t 2).delay.toNat = 0 := by
      refine ⟨(next_growth (s 2) (t 2) (a 2) (ht 2 (by decide))).trans hf.1,
        ?_,nextF,?_⟩
      · simpa only [af,hf.2.1,Nat.reduceAdd,Nat.reduceDiv] using
          next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
      · simpa only [af,nextF,Nat.reduceAdd,Nat.reduceMod] using
          next_delay (s 2) (t 2) (a 2) (ht 2 (by decide)) hf.1
    exact Or.inr ⟨oldF,ag,af,gn,fn⟩

#print axioms Direct196Overflow.AZeroBalanceSevenZeroTail.zero_balance_low_E_tail_step


/-- The original G/F/E E10 tail classification, with no H-state premise. -/
theorem low_E_three_row_tail_cases :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (_hg : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧ (s 0).high = 0)
    (_hf : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).delay.toNat = 4+(s 1).high)
    (_hE : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (_hb : a 3 = 0 ∨ a 3 = 11),
    ((s 1).high = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 5 ∧ a 3 = 11 ∧
      (t 0).high = 0 ∧ (t 2).high = 0) ∨
    ((s 1).high = 1 ∧ a 0 = 4 ∧ a 1 = 9 ∧ a 2 = 5 ∧ a 3 = 11 ∧
      (t 0).high = 1 ∧ (t 1).high = 1 ∧ (t 2).high = 0) := by
  intro s t a ht he hg hf hE hb
  have fbit : (s 1).high ≤ 1 := by
    have cap := (ht 1 (by decide)).1
    have bit := (ht 1 (by decide)).2.2.1
    have quot := (ht 1 (by decide)).2.2.2.1
    omega
  exact reset_seven_low_E_tail
    (a 0) (a 1) (a 2) (a 3) (t 0).high (t 1).high (t 2).high (s 1).high
    (ht 1 (by decide)).1
    (ht 0 (by decide)).2.2.1 (ht 1 (by decide)).2.2.1
    (ht 2 (by decide)).2.2.1 fbit
    ((ht 0 (by decide)).2.2.2.1.trans hg.2.2)
    (ht 1 (by decide)).2.2.2.1
    ((ht 2 (by decide)).2.2.2.1.trans hE.2.2)
    (by simpa only [emit,hg.1,if_true,hg.2.1,Nat.add_zero] using
      he 0 (by decide))
    (by simpa only [emit,hf.1,Nat.one_ne_zero,if_false,hf.2.1,hf.2.2] using
      he 1 (by decide))
    (by simpa only [emit,hE.1,if_true,hE.2.1] using
      he 2 (by decide)) hb

#print axioms Direct196Overflow.AZeroBalanceSevenZeroTail.low_E_three_row_tail_cases

end Direct196Overflow.AZeroBalanceSevenZeroTail
