import P196.Direct196Overflow.AZeroBalanceFourEvenCenter
import P196.Direct196Overflow.AZeroNineBalance
import P196.Direct196Overflow.AZeroHighGTrapBoundary

/-!
The same balance-four physical first-non9 suffix must output G4.
A G6 coefficient yields a next small-delay contradiction or the original
high-trap entry. The only missing next-centre room cases are handled by
the existing even-H centre theorem and the same odd-H/G carry meeting.
No balance-four G4 exit or full low-H family is excluded.
-/
namespace Direct196Overflow.AZeroBalanceFourExit
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroBalanceFiveExit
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

/-- All successor ports come from the original current H/G/F/E column.
The two H branches are distinguished by its retained current high bit. -/
theorem balance_four_six_next_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (hH : (s 0).overflow = 1)
    (hl : (s 0).low ≤ 1)
    (hbalance : (s 0).delay.toNat+(s 0).low = 4+(s 0).high)
    (hG : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).high = 1 ∧ (s 2).delay.toNat = 0)
    (hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (hbinary : a 4 = 0 ∨ a 4 = 11)
    (hg6 : a 1 = 6) :
    (t 0).overflow = 1 ∧
      ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 1) ∧
      ((t 2).overflow = 1 ∧ (t 2).low = 1 ∧
        (t 2).delay.toNat = 4+(t 2).high) ∧
      ((t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 1) ∧
      (((s 0).high = 0 ∧ a 0 = 2 ∧ (t 0).low = 0 ∧
        (t 0).delay.toNat = 2+(t 0).high) ∨
       ((s 0).high = 1 ∧ a 0 = 11 ∧ (t 0).delay.toNat ≤ 2)) := by
  have htail := tail_cases
    (fun r => s (r+1)) (fun r => t (r+1)) (fun r => a (r+1))
    (by intro r hr; exact ht (r+1) (by omega))
    (by intro r hr; exact he (r+1) (by omega))
    hG hF hE hbinary
  have tv : a 2 = 14 ∧ a 3 = 5 ∧ (t 1).high = 1 ∧ (t 3).high = 1 := by
    rcases htail with h4 | h6 | h9
    · have hx : a 1 = 4 := h4.1
      omega
    · exact h6.2
    · have hx : a 1 = 9 := h9.1
      omega
  rcases tv with ⟨f14,e5,bg1,be1⟩
  have oh : (t 0).overflow = 1 :=
    (next_overflow _ _ _ (ht 0 (by decide))).trans hH
  have og : (t 1).overflow = 0 :=
    (next_overflow _ _ _ (ht 1 (by decide))).trans hG.1
  have lg : (t 1).low = 0 := by
    simpa only [hg6,hG.2.1,Nat.reduceAdd,Nat.reduceDiv]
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
  refine ⟨oh,⟨og,lg,bg1⟩,⟨ofl,lf,df⟩,⟨oe,le,be1⟩,?_⟩
  have ha := (ht 0 (by decide)).1
  have hb := (ht 0 (by decide)).2.2.1
  have hquot := (ht 0 (by decide)).2.2.2.1
  have hem : (a 0+(s 0).low)%10+(s 0).delay.toNat = 6 := by
    simpa only [emit,hH,Nat.one_ne_zero,if_false,hg6]
      using he 0 (by decide)
  have hnum := Direct196Overflow.AZeroNineBalance.bounded_output_balance
    (a 0) (t 0).high (s 0).low (s 0).high (s 0).delay.toNat 4 6
    ha hb hl hquot hbalance hem (by decide) (by decide)
  have hm := Nat.mod_add_div (a 0+(s 0).low) 10
  rw [hnum.1] at hm
  have hinput : a 0 = 2+9*(s 0).high := by omega
  have hcases : (s 0).high = 0 ∨ (s 0).high = 1 := by omega
  rcases hcases with hh0 | hh1
  · have h2 : a 0 = 2 := by omega
    have lh : (t 0).low = 0 := by
      have hx := next_low _ _ _ (ht 0 (by decide))
      rw [h2] at hx
      have hq0 : (2+(s 0).low)/10 = 0 := by omega
      exact hx.trans hq0
    have dh : (t 0).delay.toNat = 2+(t 0).high := by
      have hx := next_delay _ _ _ (ht 0 (by decide)) hH
      have hmod : (2+(t 0).high)%10 = 2+(t 0).high :=
        Nat.mod_eq_of_lt (by omega)
      simpa only [h2,hmod] using hx
    exact Or.inl ⟨hh0,h2,lh,dh⟩
  · have h11 : a 0 = 11 := by omega
    have dh : (t 0).delay.toNat ≤ 2 := by
      have hx := next_delay _ _ _ (ht 0 (by decide)) hH
      rw [h11] at hx
      omega
    exact Or.inr ⟨hh1,h11,dh⟩

/-- The same actual balance-four non9 coefficient is4. The width
equality is retained for the odd-H next-G meeting; no extra room is assumed. -/
theorem physical_balance_four_non_nine_is_four
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hwidth : W 7 = W 6+1)
    (hfit : ∀ r, 6 ≤ r → r < 11 → j+1 < W r)
    (hroom : 2*j ≤ W 6)
    (hH : (actualState (W 6) (q 6) j).overflow = 1)
    (hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
        4+(actualState (W 6) (q 6) j).high)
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
    (hbinary : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (hnotnine : q 7 j ≠ 9) :
    q 7 j = 4 := by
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
  have htail := tail_cases
    (fun r => s 0 (r+1)) (fun r => s 1 (r+1)) (fun r => a 0 (r+1))
    (by intro r hr; exact ht 0 (by decide) (r+1) (by omega))
    (by intro r hr; exact he 0 (by decide) (r+1) (by omega))
    hG hF hE hb0
  rcases htail with h4 | h6 | h9
  · exact h4.1
  · obtain ⟨oh,gp,fp,ep,hcases⟩ :=
      balance_four_six_next_cases (s 0) (s 1) (a 0)
        (ht 0 (by decide)) (he 0 (by decide))
        hH hl hbalance hG hF hE hb0 h6.1
    have hnextroom : 2*(j+1) ≤ W 6 := by
      by_cases hn : 2*(j+1) ≤ W 6
      · exact hn
      · have widths : W 6 = 2*j ∨ W 6 = 2*j+1 := by omega
        rcases widths with heven | hodd
        · exact False.elim
            (Direct196Overflow.AZeroBalanceFourEvenCenter.physical_even_H_balance_four_impossible
              W q j ha hcols heven (by omega)
              (by
                intro r hr hrl
                have hw := hfit r (by omega) hrl
                omega)
              hH hbalance hG hF hE (hbinary 0 (by decide)))
        · have gl0 : (actualState (W 7) (q 7) (j+1)).low = 0 := gp.2.1
          have gh1 : (actualState (W 7) (q 7) (j+1)).high = 1 := gp.2.2
          have hmeet : (actualState (W 7) (q 7) (j+1)).low =
              (actualState (W 7) (q 7) (j+1)).high := by
            change DecimalDigits.carry (q 7) (j+1) =
              DecimalDigits.carry (q 7) (W 7-(j+1))
            congr 1
            omega
          omega
    rcases hcases with ⟨_hh0,_h2,hl0,hd2⟩ | ⟨_hh1,_h11,hdsmall⟩
    · exact False.elim
        (Direct196Overflow.AZeroHighGTrapBoundary.physical_delay_two_binary_tail_impossible_at_centre
          W q (j+1) ha hcols hfit (by omega) hnextroom
          ⟨oh,hl0,hd2⟩ gp fp ep (hbinary 1 (by decide)))
    · exact False.elim
        (Direct196Overflow.AZeroHighGBinaryTail.small_delay_binary_tail_impossible
          (s 1) (s 2) (a 1) (ht 1 (by decide)) (he 1 (by decide))
          oh hdsmall gp fp ep hb1)
  · exact False.elim (hnotnine h9.1)

/-- The retained G4 exit resets the same next H balance to zero and
the same suffix to G00/F110/E00. Both possible current H inputs remain. -/
theorem balance_four_four_resets_suffix
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (hH : (s 0).overflow = 1)
    (hl : (s 0).low ≤ 1)
    (hbalance : (s 0).delay.toNat+(s 0).low = 4+(s 0).high)
    (hG : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).high = 1 ∧ (s 2).delay.toNat = 0)
    (hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (hbinary : a 4 = 0 ∨ a 4 = 11)
    (hg4 : a 1 = 4) :
    ((a 0 = 0 ∧ (s 0).high = 0) ∨
      (a 0 = 9 ∧ (s 0).low = 1 ∧ (s 0).high = 1)) ∧
      ((t 0).overflow = 1 ∧ (t 0).low ≤ 1 ∧ (t 0).high ≤ 1 ∧
        (t 0).delay.toNat+(t 0).low = (t 0).high) ∧
      ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 0) ∧
      ((t 2).overflow = 1 ∧ (t 2).low = 1 ∧
        (t 2).high = 1 ∧ (t 2).delay.toNat = 0) ∧
      ((t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 0) ∧
      a 2 = 9 ∧ a 3 = 0 ∧ a 4 = 0 := by
  have htail := tail_cases
    (fun r => s (r+1)) (fun r => t (r+1)) (fun r => a (r+1))
    (by intro r hr; exact ht (r+1) (by omega))
    (by intro r hr; exact he (r+1) (by omega))
    hG hF hE hbinary
  have tv : a 2 = 9 ∧ a 3 = 0 ∧ (t 1).high = 0 ∧
      (t 2).high = 1 ∧ (t 3).high = 0 := by
    rcases htail with h4 | h6 | h9
    · exact h4.2
    · have hx : a 1 = 6 := h6.1
      omega
    · have hx : a 1 = 9 := h9.1
      omega
  rcases tv with ⟨f9,e0,bg0,bf1,be0⟩
  have ha := (ht 0 (by decide)).1
  have hb := (ht 0 (by decide)).2.2.1
  have hquot := (ht 0 (by decide)).2.2.2.1
  have hem : (a 0+(s 0).low)%10+(s 0).delay.toNat = 4 := by
    simpa only [emit,hH,Nat.one_ne_zero,if_false,hg4]
      using he 0 (by decide)
  have hnum := Direct196Overflow.AZeroNineBalance.bounded_output_balance
    (a 0) (t 0).high (s 0).low (s 0).high (s 0).delay.toNat 4 4
    ha hb hl hquot hbalance hem (by decide) (by decide)
  have hm := Nat.mod_add_div (a 0+(s 0).low) 10
  rw [hnum.1] at hm
  have hinput : a 0 = 9*(s 0).high := by omega
  have hbit : (s 0).high ≤ 1 := by omega
  have hcases : (a 0 = 0 ∧ (s 0).high = 0) ∨
      (a 0 = 9 ∧ (s 0).low = 1 ∧ (s 0).high = 1) := by
    have hc : (s 0).high = 0 ∨ (s 0).high = 1 := by omega
    rcases hc with hh0 | hh1
    · exact Or.inl ⟨by omega,hh0⟩
    · have h9 : a 0 = 9 := by omega
      have hq := hnum.1
      rw [h9,hh1] at hq
      exact Or.inr ⟨h9,by omega,hh1⟩
  have oh : (t 0).overflow = 1 :=
    (next_overflow _ _ _ (ht 0 (by decide))).trans hH
  have lh : (t 0).low = (s 0).high :=
    (next_low _ _ _ (ht 0 (by decide))).trans hnum.1
  have dh := next_delay _ _ _ (ht 0 (by decide)) hH
  have hreset : (t 0).delay.toNat+(t 0).low = (t 0).high := by
    have hx := hnum.2
    rw [← dh,← next_low _ _ _ (ht 0 (by decide))] at hx
    omega
  have og : (t 1).overflow = 0 :=
    (next_overflow _ _ _ (ht 1 (by decide))).trans hG.1
  have lg : (t 1).low = 0 := by
    simpa only [hg4,hG.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low _ _ _ (ht 1 (by decide))
  have ofl : (t 2).overflow = 1 :=
    (next_overflow _ _ _ (ht 2 (by decide))).trans hF.1
  have lf : (t 2).low = 1 := by
    simpa only [f9,hF.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low _ _ _ (ht 2 (by decide))
  have df : (t 2).delay.toNat = 0 := by
    simpa only [f9,bf1,Nat.reduceAdd,Nat.reduceMod]
      using next_delay _ _ _ (ht 2 (by decide)) hF.1
  have oe : (t 3).overflow = 0 :=
    (next_overflow _ _ _ (ht 3 (by decide))).trans hE.1
  have le : (t 3).low = 0 := by
    simpa only [e0,hE.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low _ _ _ (ht 3 (by decide))
  have d0 : a 4 = 0 := by
    have hx := he 3 (by decide)
    simpa only [emit,hE.1,if_true,hE.2.1,e0,be0,Nat.reduceAdd,Nat.reduceMod]
      using hx.symm
  exact ⟨hcases,⟨oh,by omega,hb,hreset⟩,⟨og,lg,bg0⟩,
    ⟨ofl,lf,bf1,df⟩,⟨oe,le,be0⟩,f9,e0,d0⟩

#print axioms balance_four_six_next_cases
#print axioms physical_balance_four_non_nine_is_four
#print axioms balance_four_four_resets_suffix
end Direct196Overflow.AZeroBalanceFourExit
