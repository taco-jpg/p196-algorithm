import P196.Direct196Overflow.AZeroHighGBinaryTail
import P196.Direct196Overflow.AZeroNineRoom
import P196.Direct196Overflow.AZeroActualDualTrap

/-!
A balance-five H row cannot have a physical first non9 output while its
same G/F/E suffix and the next binary D coefficient remain available.
The two columns share all four intermediate original transducer states.
The nine-step endpoint separately preserves the complete G10/F110/E00
suffix; no persistence of those ports is assumed by a finite consumer.
-/
namespace Direct196Overflow.AZeroBalanceFiveExit
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
set_option autoImplicit false
set_option Elab.async false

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

/-- The same elementary tail equations as the repeated-nine suffix,
including the input9 quotient wrap. -/
private theorem tail_numbers
    (g f e d bg bf be : Nat)
    (_hg : g ≤ 18) (_hf : f ≤ 18) (_he : e ≤ 18)
    (_hbg : bg ≤ 1) (_hbf : bf ≤ 1) (_hbe : be ≤ 1)
    (_qg : (g+bg)/10 = 0) (_qf : (f+bf)/10 = 1) (_qe : (e+be)/10 = 0)
    (_eg : (g+1)%10+(g+bg)%10 = f)
    (_ef : (f+1)%10 = e) (_ee : e%10+(e+be)%10 = d)
    (hd : d = 0 ∨ d = 11) :
    (g = 4 ∧ f = 9 ∧ e = 0 ∧ bg = 0 ∧ bf = 1 ∧ be = 0) ∨
    (g = 6 ∧ f = 14 ∧ e = 5 ∧ bg = 1 ∧ be = 1) ∨
    (g = 9 ∧ f = 9 ∧ e = 0 ∧ bg = 0 ∧ bf = 1 ∧ be = 0) := by
  have hg9 : g ≤ 9 := by omega
  have hf9 : 9 ≤ f := by omega
  have hfq : (f+1)/10 = 1 := by omega
  have hfm := Nat.mod_add_div (f+1) 10
  rw [hfq] at hfm
  have hem : e%10 = e := Nat.mod_eq_of_lt (by omega)
  have heb : (e+be)%10 = e+be := Nat.mod_eq_of_lt (by omega)
  rw [hem,heb] at _ee
  by_cases hg : g = 9
  · have bg0 : bg = 0 := by omega
    have f9 : f = 9 := by
      simpa only [hg,bg0,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using _eg.symm
    exact Or.inr (Or.inr (by omega))
  · have hgm : (g+1)%10 = g+1 := Nat.mod_eq_of_lt (by omega)
    have hgb : (g+bg)%10 = g+bg := Nat.mod_eq_of_lt (by omega)
    rw [hgm,hgb] at _eg
    rcases hd with hd | hd
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))

theorem tail_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 0)
    (hF : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).high = 1 ∧ (s 1).delay.toNat = 0)
    (hE : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (hbinary : a 3 = 0 ∨ a 3 = 11) :
    (a 0 = 4 ∧ a 1 = 9 ∧ a 2 = 0 ∧
      (t 0).high = 0 ∧ (t 1).high = 1 ∧ (t 2).high = 0) ∨
    (a 0 = 6 ∧ a 1 = 14 ∧ a 2 = 5 ∧
      (t 0).high = 1 ∧ (t 2).high = 1) ∨
    (a 0 = 9 ∧ a 1 = 9 ∧ a 2 = 0 ∧
      (t 0).high = 0 ∧ (t 1).high = 1 ∧ (t 2).high = 0) := by
  have qg := (ht 0 (by decide)).2.2.2.1.trans hG.2.2
  have qf := (ht 1 (by decide)).2.2.2.1.trans hF.2.2.1
  have qe := (ht 2 (by decide)).2.2.2.1.trans hE.2.2
  have eg : (a 0+1)%10+(a 0+(t 0).high)%10 = a 1 := by
    simpa only [emit,hG.1,if_true,hG.2.1] using he 0 (by decide)
  have ef : (a 1+1)%10 = a 2 := by
    simpa only [emit,hF.1,Nat.one_ne_zero,if_false,hF.2.1,hF.2.2.2,Nat.add_zero]
      using he 1 (by decide)
  have ee : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,hE.1,if_true,hE.2.1,Nat.add_zero] using he 2 (by decide)
  exact tail_numbers (a 0) (a 1) (a 2) (a 3)
    (t 0).high (t 1).high (t 2).high
    (ht 0 (by decide)).1 (ht 1 (by decide)).1 (ht 2 (by decide)).1
    (ht 0 (by decide)).2.2.1 (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    qg qf qe eg ef ee hbinary

/-- A literal Ginput9 preserves every suffix port on the same original
three transitions. BinaryD fixes the otherwise free next E high bit. -/
theorem nine_tail_preserves_ports
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 0)
    (hF : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).high = 1 ∧ (s 1).delay.toNat = 0)
    (hE : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (hnine : a 0 = 9)
    (hbinary : a 3 = 0 ∨ a 3 = 11) :
    a 1 = 9 ∧ a 2 = 0 ∧ a 3 = 0 ∧
      ((t 0).overflow = 0 ∧ (t 0).low = 1 ∧ (t 0).high = 0) ∧
      ((t 1).overflow = 1 ∧ (t 1).low = 1 ∧
        (t 1).high = 1 ∧ (t 1).delay.toNat = 0) ∧
      ((t 2).overflow = 0 ∧ (t 2).low = 0 ∧ (t 2).high = 0) := by
  have htail := tail_cases s t a ht he hG hF hE hbinary
  have hvals : a 1 = 9 ∧ a 2 = 0 ∧ (t 0).high = 0 ∧
      (t 1).high = 1 ∧ (t 2).high = 0 := by
    rcases htail with h4 | h6 | h9 <;> omega
  rcases hvals with ⟨f9,e0,bg0,bf1,be0⟩
  have d0 : a 3 = 0 := by
    have hx := he 2 (by decide)
    simpa only [emit,hE.1,if_true,hE.2.1,e0,be0,Nat.reduceAdd,Nat.reduceMod]
      using hx.symm
  have og : (t 0).overflow = 0 :=
    (next_overflow _ _ _ (ht 0 (by decide))).trans hG.1
  have lg : (t 0).low = 1 := by
    simpa only [hnine,hG.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low _ _ _ (ht 0 (by decide))
  have ofl : (t 1).overflow = 1 :=
    (next_overflow _ _ _ (ht 1 (by decide))).trans hF.1
  have lf : (t 1).low = 1 := by
    simpa only [f9,hF.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low _ _ _ (ht 1 (by decide))
  have df : (t 1).delay.toNat = 0 := by
    simpa only [f9,bf1,Nat.reduceAdd,Nat.reduceMod]
      using next_delay _ _ _ (ht 1 (by decide)) hF.1
  have oe : (t 2).overflow = 0 :=
    (next_overflow _ _ _ (ht 2 (by decide))).trans hE.1
  have le : (t 2).low = 0 := by
    simpa only [e0,hE.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low _ _ _ (ht 2 (by decide))
  exact ⟨f9,e0,d0,⟨og,lg,bg0⟩,⟨ofl,lf,bf1,df⟩,⟨oe,le,be0⟩⟩

private theorem balance_five_four
    (q b lo hi d : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (_hl : lo ≤ 1)
    (_hquot : (q+b)/10 = hi)
    (_hbalance : d+lo = 5+hi)
    (hem : (q+lo)%10+d = 4) :
    lo = 1 ∧ hi = 0 ∧ q = 9 ∧ b = 0 ∧ d = 4 := by
  have hd : d ≤ 4 := by omega
  have hlo : lo = 1 := by omega
  have hhi : hi = 0 := by omega
  have hd4 : d = 4 := by omega
  rw [hlo,hd4] at hem
  have hq9 : q = 9 := by omega
  exact ⟨hlo,hhi,hq9,by omega,hd4⟩

private theorem balance_five_six
    (q b lo hi d : Nat)
    (_hq : q ≤ 18) (_hb : b ≤ 1) (_hl : lo ≤ 1)
    (_hquot : (q+b)/10 = hi)
    (hbalance : d+lo = 5+hi)
    (hem : (q+lo)%10+d = 6) :
    (q+b)%10 ≤ 2 := by
  have hhib : hi = 0 ∨ hi = 1 := by omega
  have hlob : lo = 0 ∨ lo = 1 := by omega
  have hqcases : q = 1 ∨ q = 10 := by
    rcases hhib with hh | hh <;> rcases hlob with hl | hl
    all_goals
      rw [hh,hl] at hbalance
      rw [hl] at hem
      omega
  rcases hqcases with h1 | h10
  · rw [h1]
    have hm : (1+b)%10 = 1+b := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    omega
  · rw [h10]
    omega

/-- With balance five, a non9 G input either creates the same next
low trap or contradicts the next original binary column. -/
theorem balance_five_two_columns_trap_or_nine
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (ht' : ∀ r, r < 4 → Transition (t r) (b r) (u r))
    (he' : ∀ r, r < 4 → emit (t r) (b r) (u r).high = b (r+1))
    (hH : (s 0).overflow = 1)
    (hl : (s 0).low ≤ 1)
    (hbalance : (s 0).delay.toNat+(s 0).low = 5+(s 0).high)
    (hG : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).high = 1 ∧ (s 2).delay.toNat = 0)
    (hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (haBinary : a 4 = 0 ∨ a 4 = 11)
    (hbBinary : b 4 = 0 ∨ b 4 = 11) :
    ((s 0).low = 1 ∧ (s 0).high = 0 ∧ a 0 = 9 ∧
      Direct196Overflow.AZeroAbsorbingLow.LowTrapped (t 0) (t 1)) ∨
      a 1 = 9 := by
  have htail := tail_cases
    (fun r => s (r+1)) (fun r => t (r+1)) (fun r => a (r+1))
    (by intro r hr; exact ht (r+1) (by omega))
    (by intro r hr; exact he (r+1) (by omega))
    hG hF hE haBinary
  have hem : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,hH,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have qh := (ht 0 (by decide)).2.2.2.1
  have bh := (ht 0 (by decide)).2.2.1
  have oh : (t 0).overflow = 1 :=
    (next_overflow _ _ _ (ht 0 (by decide))).trans hH
  rcases htail with ⟨g4,_f9,_e0,bg0,_bf1,_be0⟩ |
      ⟨g6,f14,e5,bg1,be1⟩ | h9
  · obtain ⟨hl1,hh0,q9,bh0,_d4⟩ :=
      balance_five_four (a 0) (t 0).high (s 0).low (s 0).high (s 0).delay.toNat
        (ht 0 (by decide)).1 bh hl qh hbalance (hem.trans g4)
    have lh : (t 0).low = 1 := by
      simpa only [q9,hl1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 0 (by decide))
    have dh : (t 0).delay.toNat = 9 := by
      simpa only [q9,bh0,Nat.reduceAdd,Nat.reduceMod]
        using next_delay _ _ _ (ht 0 (by decide)) hH
    exact Or.inl ⟨hl1,hh0,q9,oh,lh,bh0,dh,bg0⟩
  · have dh : (t 0).delay.toNat ≤ 2 := by
      rw [next_delay _ _ _ (ht 0 (by decide)) hH]
      exact balance_five_six
        (a 0) (t 0).high (s 0).low (s 0).high (s 0).delay.toNat
        (ht 0 (by decide)).1 bh hl qh hbalance (hem.trans g6)
    have og : (t 1).overflow = 0 :=
      (next_overflow _ _ _ (ht 1 (by decide))).trans hG.1
    have lg : (t 1).low = 0 := by
      simpa only [g6,hG.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 1 (by decide))
    have ofl : (t 2).overflow = 1 :=
      (next_overflow _ _ _ (ht 2 (by decide))).trans hF.1
    have lf : (t 2).low = 1 := by
      simpa only [f14,hF.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 2 (by decide))
    have df : (t 2).delay.toNat = 4+(t 2).high := by
      have hb := (ht 2 (by decide)).2.2.1
      have hm : (14+(t 2).high)%10 = 4+(t 2).high := by omega
      simpa only [f14,hm] using next_delay _ _ _ (ht 2 (by decide)) hF.1
    have oe : (t 3).overflow = 0 :=
      (next_overflow _ _ _ (ht 3 (by decide))).trans hE.1
    have le : (t 3).low = 0 := by
      simpa only [e5,hE.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low _ _ _ (ht 3 (by decide))
    exact False.elim
      (Direct196Overflow.AZeroHighGBinaryTail.small_delay_binary_tail_impossible
        t u b ht' he' oh dh ⟨og,lg,bg1⟩ ⟨ofl,lf,df⟩ ⟨oe,le,be1⟩ hbBinary)
  · exact Or.inr h9.1

/-- A complete physical successor excludes the same low-trap alternative.
Only current H centre room is assumed; the forced Hinput9 supplies the
next-column room by the original parity and carry-meeting argument. -/
theorem physical_balance_five_forces_nine
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, 6 ≤ r → r < 11 → j+1 < W r)
    (hwidth : W 6 ≤ W 7)
    (hroom : 2*j ≤ W 6)
    (hH : (actualState (W 6) (q 6) j).overflow = 1)
    (hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
      5+(actualState (W 6) (q 6) j).high)
    (hG : (actualState (W 7) (q 7) j).overflow = 0 ∧
      (actualState (W 7) (q 7) j).low = 1 ∧
      (actualState (W 7) (q 7) j).high = 0)
    (hF : (actualState (W 8) (q 8) j).overflow = 1 ∧
      (actualState (W 8) (q 8) j).low = 1 ∧
      (actualState (W 8) (q 8) j).high = 1 ∧
      (actualState (W 8) (q 8) j).delay.toNat = 0)
    (hE : (actualState (W 9) (q 9) j).overflow = 0 ∧
      (actualState (W 9) (q 9) j).low = 0 ∧
      (actualState (W 9) (q 9) j).high = 0)
    (hbinary : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11) :
    q 7 j = 9 := by
  let s : Nat → Nat → State :=
    fun c r => actualState (W (r+6)) (q (r+6)) (j+c)
  let a : Nat → Nat → Nat := fun c r => q (r+6) (j+c)
  have ht : ∀ c, c < 2 → ∀ r, r < 4 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r hr
    have hi : j+c < W (r+6) := by
      have hw := hfit (r+6) (by omega) (by omega)
      omega
    simpa only [s,a,Nat.add_assoc] using
      actual_transition_full (W (r+6)) (q (r+6))
        (ha (r+6) (by omega)) (j+c) hi
  have he : ∀ c, c < 2 → ∀ r, r < 4 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r hr
    have hi : j+c < W (r+6) := by
      have hw := hfit (r+6) (by omega) (by omega)
      omega
    have hinext : j+c < W ((r+6)+1) := by
      have hw := hfit ((r+6)+1) (by omega) (by omega)
      omega
    simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
      (actual_emit_full (W (r+6)) (q (r+6))
        (ha (r+6) (by omega)) (j+c) hi).trans
          (hcols (r+6) (by omega) (j+c) hinext).symm
  have hl : (s 0 0).low ≤ 1 := by
    have hj : j < W 6 := by
      have hw := hfit 6 (by decide) (by decide)
      omega
    simpa only [s,actualState,Nat.reduceAdd,Nat.add_zero] using
      carry_bounded (q 6) (W 6) (ha 6 (by decide)).2.2.1 j (by omega)
  have hb0 : a 0 4 = 0 ∨ a 0 4 = 11 := hbinary 0 (by decide)
  have hb1 : a 1 4 = 0 ∨ a 1 4 = 11 := hbinary 1 (by decide)
  have hresult := balance_five_two_columns_trap_or_nine
    (s 0) (s 1) (s 2) (a 0) (a 1)
    (ht 0 (by decide)) (he 0 (by decide))
    (ht 1 (by decide)) (he 1 (by decide))
    hH hl hbalance hG hF hE hb0 hb1
  rcases hresult with ⟨hl1,hh0,h9,htrap⟩ | hnine
  · have hlow : (actualState (W 6) (q 6) j).low = 1 := hl1
    have hhigh : (actualState (W 6) (q 6) j).high = 0 := hh0
    have hinput : q 6 j = 9 := h9
    have hstrict : 2*j < W 6 := by
      by_cases hlt : 2*j < W 6
      · exact hlt
      · have hmeet : (actualState (W 6) (q 6) j).low =
            (actualState (W 6) (q 6) j).high := by
          change DecimalDigits.carry (q 6) j = DecimalDigits.carry (q 6) (W 6-j)
          congr 1
          omega
        omega
    have hnext : 2*(j+1) < W 6 :=
      Direct196Overflow.AZeroNineRoom.actual_nine_advances_room
        (q 6) (W 6) j (ha 6 (by decide)) hstrict hlow hhigh hinput
    exact False.elim
      (Direct196Overflow.AZeroActualDualTrap.physical_successor_avoids_low_trap
        (q 6) (q 7) (W 6) (W 7) (j+1)
        (ha 6 (by decide)) (ha 7 (by decide)) hwidth (by omega)
        (by intro i hi; exact (hcols 6 (by decide) i
          (by change i < W 7; exact Nat.lt_of_lt_of_le hi hwidth)).symm) htrap)
  · exact hnine

#print axioms tail_cases
#print axioms nine_tail_preserves_ports
#print axioms balance_five_two_columns_trap_or_nine
#print axioms physical_balance_five_forces_nine
end Direct196Overflow.AZeroBalanceFiveExit
