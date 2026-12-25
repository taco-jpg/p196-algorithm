import P196.Direct196Overflow.AZeroSevenRetainedContinuation
import P196.Direct196Overflow.AZeroActualDualTrap

/-!
The second G2 arm forces the original F/E high trap after one more binary column.
The physical exclusion reuses the existing whole-row trap theorem and retains
its explicit width and folded-room guards.
-/
namespace Direct196Overflow.AZeroSevenRetainedTwoTrap
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroHighIResetSevenContinuation
open Direct196Overflow.AZeroSevenRetainedContinuation
open Direct196Overflow.AZeroAbsorbingHigh
set_option autoImplicit false
set_option Elab.async false

private theorem zero_one_binary_inputs (e b d : Nat)
    (_cap : e ≤ 18) (_bit : b ≤ 1) (_quot : (e+b)/10 = 1)
    (he : e%10+(e+b)%10 = d) (hd : d = 0 ∨ d = 11) :
    (e = 10 ∧ b = 0 ∧ d = 0) ∨ (e = 15 ∧ b = 1 ∧ d = 11) := by
  have enine : e ≠ 9 := by
    intro e9
    have b1 : b = 1 := by omega
    simp only [e9,b1,Nat.reduceAdd,(show (9 : Nat) % 10 = 9 by decide),(show (10 : Nat) % 10 = 0 by decide)] at he
    rcases hd with d0 | d11 <;> omega
  have ediv : e/10 = 1 := by omega
  have em0 := Nat.mod_add_div e 10
  have em1 := Nat.mod_add_div (e+b) 10
  rw [ediv] at em0
  rw [_quot] at em1
  rcases hd with d0 | d11
  · exact Or.inl ⟨by omega,by omega,d0⟩
  · exact Or.inr ⟨by omega,by omega,d11⟩

private theorem low_zero_five_tail_trap
    (g f e g' f' e' : State) (x y z d : Nat)
    (hgstep : Transition g x g') (hfstep : Transition f y f')
    (hestep : Transition e z e')
    (hge : emit g x g'.high = y) (hfe : emit f y f'.high = z)
    (hed : emit e z e'.high = d)
    (hg : g.overflow = 0 ∧ g.low = 0 ∧ g.high = 1)
    (hf : f.overflow = 1 ∧ f.low = 0 ∧ f.high ≤ 1 ∧
      f.delay.toNat = 5+f.high)
    (he : e.overflow = 0 ∧ e.low = 0 ∧ e.high = 1)
    (hcap : x ≤ 11) (hb : d = 0 ∨ d = 11) :
    HighTrapped f' e' := by
  have eg : x%10+(x+g'.high)%10 = y := by
    simpa only [emit,hg.1,if_true,hg.2.1,Nat.add_zero] using hge
  have ef : y%10+(5+f.high) = z := by
    simpa only [emit,hf.1,Nat.one_ne_zero,if_false,hf.2.1,
      hf.2.2.2,Nat.add_zero] using hfe
  have ee : z%10+(z+e'.high)%10 = d := by
    simpa only [emit,he.1,if_true,he.2.1,Nat.add_zero] using hed
  have ec := zero_one_binary_inputs z e'.high d hestep.1 hestep.2.2.1
    (hestep.2.2.2.1.trans he.2.2) ee hb
  have zlo : 10 ≤ z := by rcases ec with h0 | h11 <;> omega
  have gbit := hgstep.2.2.1
  have gquot := hgstep.2.2.2.1.trans hg.2.2
  have x9 : x = 9 := by
    by_cases hx9 : x = 9
    · exact hx9
    · have xd : x/10 = 1 := by omega
      have xm0 := Nat.mod_add_div x 10
      have xm1 := Nat.mod_add_div (x+g'.high) 10
      rw [xd] at xm0
      rw [gquot] at xm1
      have ysmall : y ≤ 3 := by omega
      have yr : y < 10 := by omega
      rw [Nat.mod_eq_of_lt yr] at ef
      have fbit := hf.2.2.1
      omega
  have gb1 : g'.high = 1 := by
    rw [x9] at gquot
    omega
  have y9 : y = 9 := by
    simpa only [x9,gb1,Nat.reduceAdd,(show (9 : Nat) % 10 = 9 by decide),(show (10 : Nat) % 10 = 0 by decide)] using eg.symm
  rw [y9] at ef
  simp only [(show (9 : Nat) % 10 = 9 by decide)] at ef
  have fbit := hf.2.2.1
  have z15 : z = 15 := by rcases ec with h0 | h11 <;> omega
  have fhi : f.high = 1 := by omega
  have eb1 : e'.high = 1 := by rcases ec with h0 | h11 <;> omega
  have fbit' := hfstep.2.2.1
  have fq := hfstep.2.2.2.1
  rw [y9,fhi] at fq
  have fb1 : f'.high = 1 := by omega
  have fgrow : f'.overflow = 1 := by
    have hx := congrArg State.overflow hfstep.2.2.2.2
    simpa only [nextState,hf.1] using hx
  have flow : f'.low = 0 := by
    have hx := congrArg State.low hfstep.2.2.2.2
    simpa only [nextState,y9,hf.2.1,Nat.add_zero,Nat.reduceDiv] using hx
  have fdelay : f'.delay.toNat = 0 := by
    have hx := congrArg (fun s : State => s.delay.toNat) hfstep.2.2.2.2
    simpa [nextState,hf.1,y9,fb1] using hx
  exact ⟨fgrow,flow,fb1,fdelay,eb1⟩

private def TwoEntry (s : Nat → State) : Prop :=
  ((s 6).overflow = 1 ∧ (s 6).delay.toNat ≤ 2) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 0 ∧ (s 8).high ≤ 1 ∧
    (s 8).delay.toNat = 5+(s 8).high) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 1)

private theorem two_entry
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ZeroRetained s) (hinputs : ZeroTailInputs a) (hg2 : a 7 = 2) :
    TwoEntry t := by
  have tail : a 6 = 11 ∧ a 8 = 5 ∧ a 9 = 5 ∧ a 10 = 11 := by
    rcases hinputs with ⟨_h,g0,_f,_e,_d⟩ | ⟨h11,_g2,f5,e5,d11⟩ |
      ⟨_h,g7,_f,_e,_d⟩
    · omega
    · exact ⟨h11,f5,e5,d11⟩
    · omega
  obtain ⟨vh,vf,ve,vd⟩ := tail
  rcases hp with ⟨_pg,_pl,_ph,_pb,_l,_k,_j,_i,h,g,f,e⟩
  have no : ∀ r, 1 ≤ r → r < 10 → (t r).overflow = (s r).overflow := by
    intro r hr hl
    have hx := congrArg State.overflow (ht r hr hl).2.2.2.2
    simpa only [nextState] using hx
  have nl : ∀ r, 1 ≤ r → r < 10 →
      (t r).low = (a r+(s r).low)/10 := by
    intro r hr hl
    have hx := congrArg State.low (ht r hr hl).2.2.2.2
    simpa only [nextState] using hx
  have hb := (ht 6 (by decide) (by decide)).2.2.1
  have hd : (t 6).delay.toNat = (11+(t 6).high)%10 := by
    have hx := congrArg (fun v : State => v.delay.toNat)
      (ht 6 (by decide) (by decide)).2.2.2.2
    simpa [nextState,h.1,vh] using hx
  have hdsmall : (t 6).delay.toNat ≤ 2 := by
    have hq : (11+(t 6).high)/10 = 1 := by omega
    have hm := Nat.mod_add_div (11+(t 6).high) 10
    rw [hq] at hm
    omega
  have gb := (ht 7 (by decide) (by decide)).2.2.1
  have glt : 2+(t 7).high < 10 := by omega
  have bg : (t 7).high = 1 := by
    have eg : 2+(2+(t 7).high) = 5 := by
      simpa only [emit,g.1,if_true,g.2.1,hg2,vf,Nat.add_zero,
        (show (2 : Nat) % 10 = 2 by decide),Nat.mod_eq_of_lt glt] using he 7 (by decide) (by decide)
    omega

  have fb := (ht 8 (by decide) (by decide)).2.2.1
  have flt : 5+(t 8).high < 10 := by omega
  have fd : (t 8).delay.toNat = 5+(t 8).high := by
    have hx := congrArg (fun v : State => v.delay.toNat)
      (ht 8 (by decide) (by decide)).2.2.2.2
    simpa [nextState,f.1,vf,Nat.mod_eq_of_lt flt] using hx
  have eb := (ht 9 (by decide) (by decide)).2.2.1
  have elt : 5+(t 9).high < 10 := by omega
  have be : (t 9).high = 1 := by
    have ee : 5+(5+(t 9).high) = 11 := by
      simpa only [emit,e.1,if_true,e.2.1,ve,vd,Nat.add_zero,
        (show (5 : Nat) % 10 = 5 by decide),Nat.mod_eq_of_lt elt] using he 9 (by decide) (by decide)
    omega
  refine ⟨⟨(no 6 (by decide) (by decide)).trans h.1,hdsmall⟩,
    ⟨(no 7 (by decide) (by decide)).trans g.1,?_,bg⟩,
    ⟨(no 8 (by decide) (by decide)).trans f.1,?_,fb,fd⟩,
    ⟨(no 9 (by decide) (by decide)).trans e.1,?_,be⟩⟩
  · simpa only [hg2,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 7 (by decide) (by decide)
  · simpa only [vf,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 8 (by decide) (by decide)
  · simpa only [ve,e.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using nl 9 (by decide) (by decide)

private theorem entry_binary_forces_trap
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : TwoEntry s) (hb : a 10 = 0 ∨ a 10 = 11) :
    HighTrapped (t 8) (t 9) := by
  obtain ⟨h,g,f,e⟩ := hp
  have eh : (a 6+(s 6).low)%10+(s 6).delay.toNat = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false]
      using he 6 (by decide) (by decide)
  have hm := Nat.mod_lt (a 6+(s 6).low) (by decide : 0 < 10)
  have hcap : a 7 ≤ 11 := by have hd := h.2; omega
  exact low_zero_five_tail_trap
    (s 7) (s 8) (s 9) (t 7) (t 8) (t 9) (a 7) (a 8) (a 9) (a 10)
    (ht 7 (by decide) (by decide)) (ht 8 (by decide) (by decide))
    (ht 9 (by decide) (by decide))
    (he 7 (by decide) (by decide)) (he 8 (by decide) (by decide))
    (he 9 (by decide) (by decide)) g f e hcap hb

/-- The same three original columns force the F/E high trap at their shared final tuple. -/
theorem seven_retained_two_forces_F_trap :
    ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_htm : ∀ r, 1 ≤ r → r < 10 → Transition (u r) (c r) (v r))
    (_hem : ∀ r, 1 ≤ r → r < 10 →
      emit (u r) (c r) (v r).high = c (r+1))
    (_hp : SevenRetained s)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11)
    (_hbm : c 10 = 0 ∨ c 10 = 11) (_hg2 : b 7 = 2),
    HighTrapped (v 8) (v 9) := by
  intro s t u v a b c ht he htn hen htm hem hp hb hbn hbm hg2
  obtain ⟨_p,_l,_k,_j,_i,_h,_g,_f,_e,_d,ports,inputs⟩ :=
    seven_retained_two_columns s t u a b ht he htn hen hp hb hbn
  have entry := two_entry t u b htn hen ports inputs hg2
  exact entry_binary_forces_trap u v c htm hem entry hbm

/-- The existing physical trap exclusion is applied at column j+3 of the original F/E rows. -/
theorem physical_seven_retained_two_impossible :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hwidthFE : W 8 ≤ W 9)
    (_hroomF : 2*(j+3) ≤ W 8)
    (_hp : SevenRetained (fun r => actualState (W r) (q r) j))
    (_hb : ∀ k, k < 3 → q 10 (j+k) = 0 ∨ q 10 (j+k) = 11)
    (_hg2 : q 7 (j+1) = 2), False := by
  intro W q j ha hcols hfit hwidthFE hroomF hp hb hg2
  have fits : ∀ k, k < 3 → ∀ r, 1 ≤ r → r < 11 → j+k < W r := by
    intro k hk r hr hrl
    have hx := hfit r hr hrl
    omega
  have th : ∀ k, k < 3 → ∀ r, 1 ≤ r → r < 10 →
      Transition (actualState (W r) (q r) (j+k)) (q r (j+k))
        (actualState (W r) (q r) (j+(k+1))) := by
    intro k hk r hr hrl
    simpa only [Nat.add_assoc] using
      actual_transition_full (W r) (q r) (ha r (by omega)) (j+k)
        (fits k hk r hr (by omega))
  have eh : ∀ k, k < 3 → ∀ r, 1 ≤ r → r < 10 →
      emit (actualState (W r) (q r) (j+k)) (q r (j+k))
        (actualState (W r) (q r) (j+(k+1))).high = q (r+1) (j+k) := by
    intro k hk r hr hrl
    have hx := (actual_emit_full (W r) (q r) (ha r (by omega)) (j+k)
      (fits k hk r hr (by omega))).trans
        (hcols r hrl (j+k) (fits k hk (r+1) (by omega) (by omega))).symm
    simpa only [Nat.add_assoc] using hx
  have htrap : HighTrapped
      (actualState (W 8) (q 8) (j+3)) (actualState (W 9) (q 9) (j+3)) := by
    simpa only [Nat.add_zero,Nat.reduceAdd] using
      seven_retained_two_forces_F_trap
        (fun r => actualState (W r) (q r) (j+0))
        (fun r => actualState (W r) (q r) (j+1))
        (fun r => actualState (W r) (q r) (j+2))
        (fun r => actualState (W r) (q r) (j+3))
        (fun r => q r (j+0)) (fun r => q r (j+1)) (fun r => q r (j+2))
        (th 0 (by decide)) (eh 0 (by decide))
        (th 1 (by decide)) (eh 1 (by decide))
        (th 2 (by decide)) (eh 2 (by decide))
        hp (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide)) hg2
  exact Direct196Overflow.AZeroActualDualTrap.physical_successor_avoids_high_trap
    (q 8) (q 9) (W 8) (W 9) (j+3)
    (ha 8 (by decide)) (ha 9 (by decide)) hwidthFE hroomF
    (by
      intro i hi
      have hit : i < W 9 := Nat.lt_of_lt_of_le hi hwidthFE
      exact (hcols 8 (by decide) i hit).symm)
    htrap

#print axioms seven_retained_two_forces_F_trap
#print axioms physical_seven_retained_two_impossible
end Direct196Overflow.AZeroSevenRetainedTwoTrap
