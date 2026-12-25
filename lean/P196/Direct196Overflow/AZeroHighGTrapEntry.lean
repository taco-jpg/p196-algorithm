import P196.Direct196Overflow.AZeroAbsorbingHigh

/-!
A sharp boundary case beyond the small-delay binary-tail obstruction.
The same H/G/F/E column with H low0 and delay2+high forces the next
H/G pair into the already established high trap.
-/
namespace Direct196Overflow.AZeroHighGTrapEntry
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingHigh
set_option autoImplicit false
set_option Elab.async false

private theorem entry_scalar
    (h g f e d bh bg bf be eta phi : Nat)
    (_hh : h ≤ 18) (_hg : g ≤ 18) (_hf : f ≤ 18) (_he : e ≤ 18)
    (_hbh : bh ≤ 1) (_hbg : bg ≤ 1) (_hbf : bf ≤ 1) (_hbe : be ≤ 1)
    (_qh : (h+bh)/10 = eta) (_qg : (g+bg)/10 = 1)
    (_qf : (f+bf)/10 = phi) (_qe : (e+be)/10 = 1)
    (_eh : h%10+(2+eta) = g)
    (_eg : g%10+(g+bg)%10 = f)
    (_ef : (f+1)%10+(4+phi) = e)
    (_ee : e%10+(e+be)%10 = d)
    (hd : d = 0 ∨ d = 11) :
    h = 9 ∧ eta = 1 ∧ bh = 1 ∧ bg = 1 := by
  have heta : eta = 0 ∨ eta = 1 := by omega
  have hphi : phi = 0 ∨ phi = 1 := by omega
  rcases heta with heta | heta <;>
    rcases hphi with hphi | hphi <;>
    rcases hd with hd | hd <;> omega

/-- The original nextState equalities are retained. -/
theorem delay_two_column_forces_high_trap
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (hH : (s 0).overflow = 1 ∧ (s 0).low = 0 ∧
      (s 0).delay.toNat = 2+(s 0).high)
    (hG : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).delay.toNat = 4+(s 2).high)
    (hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (hb : a 4 = 0 ∨ a 4 = 11) :
    HighTrapped (t 0) (t 1) := by
  have qH := (ht 0 (by decide)).2.2.2.1
  have qG := (ht 1 (by decide)).2.2.2.1.trans hG.2.2
  have qF := (ht 2 (by decide)).2.2.2.1
  have qE := (ht 3 (by decide)).2.2.2.1.trans hE.2.2
  have eH : a 0%10+(2+(s 0).high) = a 1 := by
    simpa only [emit,hH.1,Nat.one_ne_zero,if_false,hH.2.1,
      Nat.add_zero,hH.2.2] using he 0 (by decide)
  have eG : a 1%10+(a 1+(t 1).high)%10 = a 2 := by
    simpa only [emit,hG.1,if_true,hG.2.1,Nat.add_zero]
      using he 1 (by decide)
  have eF : (a 2+1)%10+(4+(s 2).high) = a 3 := by
    simpa only [emit,hF.1,Nat.one_ne_zero,if_false,hF.2.1,hF.2.2]
      using he 2 (by decide)
  have eE : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,hE.1,if_true,hE.2.1,Nat.add_zero]
      using he 3 (by decide)
  obtain ⟨ha0,_hhigh,ht0,ht1⟩ := entry_scalar
    (a 0) (a 1) (a 2) (a 3) (a 4)
    (t 0).high (t 1).high (t 2).high (t 3).high
    (s 0).high (s 2).high
    (ht 0 (by decide)).1 (ht 1 (by decide)).1
    (ht 2 (by decide)).1 (ht 3 (by decide)).1
    (ht 0 (by decide)).2.2.1 (ht 1 (by decide)).2.2.1
    (ht 2 (by decide)).2.2.1 (ht 3 (by decide)).2.2.1
    qH qG qF qE eH eG eF eE hb
  have hover : (t 0).overflow = 1 := by
    have hx := congrArg State.overflow (ht 0 (by decide)).2.2.2.2
    simpa only [nextState,hH.1] using hx
  have hlow : (t 0).low = 0 := by
    have hx := congrArg State.low (ht 0 (by decide)).2.2.2.2
    simpa only [nextState,hH.2.1,ha0,Nat.add_zero,Nat.reduceDiv] using hx
  have hdelay : (t 0).delay.toNat = 0 := by
    have hx := congrArg (fun v : State => v.delay.toNat)
      (ht 0 (by decide)).2.2.2.2
    simpa [nextState,hH.1,ha0,ht0] using hx
  exact ⟨hover,hlow,ht0,hdelay,ht1⟩

#print axioms delay_two_column_forces_high_trap
end Direct196Overflow.AZeroHighGTrapEntry
