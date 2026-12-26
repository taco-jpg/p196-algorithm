import P196.Direct196Overflow.AZeroFourteenFourNext
import P196.Direct196Overflow.AZeroFourteenNineNext
import P196.Direct196Overflow.AZeroFullHighTrap
import P196.Direct196Overflow.AZeroHighGTrapEntry

/-!
The same two original binary columns give a complete G4/G6/G9 split
from FourteenSurvivor. G6 enters the accepted H/G high trap. The full-row
high-trap consumer removes both trap alternatives without a centre guard.
-/
namespace Direct196Overflow.AZeroFourteenPhysicalCover
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroDelayFourteen
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroFourteenFourNext
open Direct196Overflow.AZeroFourteenNineNext
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroFullHighTrap
open Direct196Overflow.AZeroHighGBinaryTail
open Direct196Overflow.AZeroHighGTrapEntry
set_option autoImplicit false
set_option Elab.async false

def FourteenContinuation (s t : Nat → State) (a : Nat → Nat) : Prop :=
  ((s 6).high = 1 ∧ FourteenFourColumn s a ∧ FourteenFourSurvivor t) ∨
  ((s 6).high = 0 ∧ FourteenNineColumn s a ∧ FourteenNineSurvivor t)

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
    (if s.overflow = 0 then (-1 : Int) else Int.ofNat ((q+t.high)%10)).toNat at hx
  rw [hg] at hx
  change t.delay.toNat = (q+t.high)%10 at hx
  exact hx

private theorem six_enters_high_trap
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hs : FourteenSurvivor s)
    (hb0 : a 10 = 0 ∨ a 10 = 11) (hb1 : b 10 = 0 ∨ b 10 = 11)
    (hg6 : a 7 = 6) : HighTrapped (u 6) (u 7) := by
  rcases hs with ⟨_p,_l,_k,_j,_i,h,g,f,e⟩
  have tail := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
    (fun r => a (r+7))
    (by intro r hr; exact ht0 (r+7) (by omega) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.reduceAdd]
        using he0 (r+7) (by omega) (by omega))
    g f e hb0
  have six : a 8 = 14 ∧ a 9 = 5 ∧ (t 7).high = 1 ∧ (t 9).high = 1 := by
    rcases tail with four | six | nine
    · omega
    · exact six.2
    · omega
  obtain ⟨f14,e5,bg1,be1⟩ := six
  have eh : (a 6+1)%10+(s 6).delay.toNat = 6 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,hg6]
      using he0 6 (by decide) (by decide)
  have qh := (ht0 6 (by decide) (by decide)).2.2.2.1
  have bh := (ht0 6 (by decide) (by decide)).2.2.1
  have etaBound := h.2.2.1
  have oldbalance := h.2.2.2
  have ah : a 6 = 2+9*(s 6).high := by omega
  have hg := (next_growth (s 6) (t 6) (a 6)
    (ht0 6 (by decide) (by decide))).trans h.1
  have hd := next_delay (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide)) h.1
  have gg := (next_growth (s 7) (t 7) (a 7)
    (ht0 7 (by decide) (by decide))).trans g.1
  have gl : (t 7).low = 0 := by
    simpa only [hg6,g.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 7) (t 7) (a 7) (ht0 7 (by decide) (by decide))
  have fg := (next_growth (s 8) (t 8) (a 8)
    (ht0 8 (by decide) (by decide))).trans f.1
  have fl : (t 8).low = 1 := by
    simpa only [f14,f.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 8) (t 8) (a 8) (ht0 8 (by decide) (by decide))
  have fd := next_delay (s 8) (t 8) (a 8) (ht0 8 (by decide) (by decide)) f.1
  have bf := (ht0 8 (by decide) (by decide)).2.2.1
  have fdelay : (t 8).delay.toNat = 4+(t 8).high := by
    rw [f14] at fd
    omega
  have eg := (next_growth (s 9) (t 9) (a 9)
    (ht0 9 (by decide) (by decide))).trans e.1
  have el : (t 9).low = 0 := by
    simpa only [e5,e.2.1,Nat.add_zero,Nat.reduceDiv]
      using next_low (s 9) (t 9) (a 9) (ht0 9 (by decide) (by decide))
  have ec : (s 6).high = 0 ∨ (s 6).high = 1 := by omega
  rcases ec with etaZero | etaOne
  · have a2 : a 6 = 2 := by omega
    have hl : (t 6).low = 0 := by
      simpa only [a2,h.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using next_low (s 6) (t 6) (a 6) (ht0 6 (by decide) (by decide))
    have hdelay : (t 6).delay.toNat = 2+(t 6).high := by
      rw [a2] at hd
      omega
    exact delay_two_column_forces_high_trap
      (fun r => t (r+6)) (fun r => u (r+6)) (fun r => b (r+6))
      (by intro r hr; exact ht1 (r+6) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.reduceAdd]
          using he1 (r+6) (by omega) (by omega))
      ⟨hg,hl,hdelay⟩ ⟨gg,gl,bg1⟩ ⟨fg,fl,fdelay⟩ ⟨eg,el,be1⟩ hb1
  · have a11 : a 6 = 11 := by omega
    have hsmall : (t 6).delay.toNat ≤ 2 := by
      rw [a11] at hd
      omega
    exact (small_delay_binary_tail_impossible
      (fun r => t (r+6)) (fun r => u (r+6)) (fun r => b (r+6))
      (by intro r hr; exact ht1 (r+6) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.reduceAdd]
          using he1 (r+6) (by omega) (by omega))
      hg hsmall ⟨gg,gl,bg1⟩ ⟨fg,fl,fdelay⟩ ⟨eg,el,be1⟩ hb1).elim

theorem fourteen_two_columns_cover :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht0 : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he0 : ∀ r, 1 ≤ r → r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_ht1 : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he1 : ∀ r, 1 ≤ r → r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hs : FourteenSurvivor s)
    (_hb0 : a 10 = 0 ∨ a 10 = 11) (_hb1 : b 10 = 0 ∨ b 10 = 11),
    HighTrapped (u 1) (u 2) ∨ HighTrapped (u 6) (u 7) ∨
    FourteenContinuation s t a := by
  intro s t u a b ht0 he0 ht1 he1 hs hb0 hb1
  have hcases : a 7 = 4 ∨ a 7 = 6 ∨ a 7 = 9 := by
    rcases hs with ⟨_p,_l,_k,_j,_i,_h,g,f,e⟩
    have z := tail_cases (fun r => s (r+7)) (fun r => t (r+7))
      (fun r => a (r+7))
      (by intro r hr; exact ht0 (r+7) (by omega) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.reduceAdd]
          using he0 (r+7) (by omega) (by omega))
      g f e hb0
    rcases z with four | six | nine
    · exact Or.inl four.1
    · exact Or.inr (Or.inl six.1)
    · exact Or.inr (Or.inr nine.1)
  rcases hcases with four | six | nine
  · obtain ⟨etaOne,z⟩ := fourteen_survivor_four_two_columns
      s t u a b ht0 he0 ht1 he1 hs hb0 hb1 four
    rcases z with trapped | high
    · exact Or.inl trapped
    · exact Or.inr (Or.inr (Or.inl ⟨etaOne,high⟩))
  · exact Or.inr (Or.inl
      (six_enters_high_trap s t u a b ht0 he0 ht1 he1 hs hb0 hb1 six))
  · exact Or.inr (Or.inr (Or.inr
      (fourteen_survivor_nine_two_columns s t u a b ht0 he0 ht1 he1 hs hb0 nine)))

theorem physical_fourteen_two_columns_cover :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hwidthPL : W 1 ≤ W 2) (_hwidthHG : W 6 ≤ W 7)
    (_hs : FourteenSurvivor (fun r => actualState (W r) (q r) j))
    (_hb0 : q 10 j = 0 ∨ q 10 j = 11)
    (_hb1 : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    FourteenContinuation
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1)) (fun r => q r j) := by
  intro W q j ha hcols hfit hwidthPL hwidthHG hs hb0 hb1
  have z := fourteen_two_columns_cover
    (fun r => actualState (W r) (q r) j)
    (fun r => actualState (W r) (q r) (j+1))
    (fun r => actualState (W r) (q r) (j+2))
    (fun r => q r j) (fun r => q r (j+1))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) j
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) j
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl j
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        actual_transition_full (W r) (q r) (ha r (by omega)) (j+1)
          (by have hh := hfit r hr (by omega); omega))
    (by
      intro r hr hrl
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (actual_emit_full (W r) (q r) (ha r (by omega)) (j+1)
          (by have hh := hfit r hr (by omega); omega)).trans
          (hcols r hrl (j+1)
            (by have hh := hfit (r+1) (by omega) (by omega); omega)).symm)
    hs hb0 hb1
  have mapPL : ∀ i, i < W 1 → nextColumns (q 1) (W 1) i = q 2 i := by
    intro i hi
    exact (hcols 1 (by decide) i
      (by change i < W 2; exact Nat.lt_of_lt_of_le hi hwidthPL)).symm
  have mapHG : ∀ i, i < W 6 → nextColumns (q 6) (W 6) i = q 7 i := by
    intro i hi
    exact (hcols 6 (by decide) i
      (by change i < W 7; exact Nat.lt_of_lt_of_le hi hwidthHG)).symm
  rcases z with trappedPL | trappedHG | kept
  · exact ((physical_successor_avoids_high_trap_full
      (q 1) (q 2) (W 1) (W 2) (j+2)
      (ha 1 (by decide)) (ha 2 (by decide)) hwidthPL mapPL) trappedPL).elim
  · exact ((physical_successor_avoids_high_trap_full
      (q 6) (q 7) (W 6) (W 7) (j+2)
      (ha 6 (by decide)) (ha 7 (by decide)) hwidthHG mapHG) trappedHG).elim
  · exact kept

#print axioms fourteen_two_columns_cover
#print axioms physical_fourteen_two_columns_cover
end Direct196Overflow.AZeroFourteenPhysicalCover
