import P196.Direct196Nongrowth.KFourUnitFourReflectedMinimumCore

/-!
The first genuine non-nine exit of the SAME mixed carry path.
Only the old finite first-exit proof is copied locally, because its
historical declaration is private. No imported private alias is used.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourFirstMixedExitCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourReflectedMinimumCore

set_option autoImplicit false
set_option Elab.async false

def QExitSide (Q Z Y : Nat → Nat) (K i : Nat) : Prop :=
  (Q i ≤ 8 ∧ carry Q i = 1 ∧ carry Q (K - i) = 0 ∧
    carry Q (i + 1) = 0 ∧ Z i = Q i + 10 ∧
    carry Z i = 0 ∧ carry Z (K + 1 - i) = 1 ∧
    carry Z (i + 1) = 1 ∧ Y i = 2 * Q i + carry Z (K - i)) ∨
  (10 ≤ Q i ∧ Q i ≤ 18 ∧ carry Q i = 0 ∧ carry Q (K - i) = 1 ∧
    carry Q (i + 1) = 1 ∧ Z i + 10 = Q i ∧
    carry Z i = 1 ∧ carry Z (K + 1 - i) = 0 ∧
    carry Z (i + 1) = 0 ∧ Y i = 2 * Z i + 1 + carry Z (K - i))

def YExitSide (Y A : Nat → Nat) (K i : Nat) : Prop :=
  (Y i ≤ 8 ∧ carry Y i = 1 ∧ carry Y (K + 1 - i) = 0 ∧
    carry Y (i + 1) = 0 ∧ A i = 2 * Y i + 1 + carry Y (K - i)) ∨
  (Y i = 9 ∧ carry Y i + carry Y (K + 1 - i) = 1 ∧
    carry Y (i + 1) = carry Y i ∧
    carry Y (K - i) = carry Y (K + 1 - i) ∧ A i = 9) ∨
  (10 ≤ Y i ∧ Y i ≤ 18 ∧ carry Y i = 0 ∧
    carry Y (K + 1 - i) = 1 ∧ carry Y (i + 1) = 1 ∧
    A i + 20 = 2 * Y i + carry Y (K - i))

structure FirstExitPorts (Q Z Y A : Nat → Nat) (K i : Nat) : Prop where
  different : Q i ≠ 9
  q_inner_bit : carry Q (K - 1 - i) ≤ 1
  z_inner_bit : carry Z (K - i) ≤ 1
  y_inner_bit : carry Y (K - i) ≤ 1
  q_side : QExitSide Q Z Y K i
  y_side : YExitSide Y A K i

def InteriorExitCells (Q Z Y : Nat → Nat) (K i : Nat) : Prop :=
  (Q i = 2 ∧ Z i = 12 ∧ Y i = 4 ∧
    carry Z (K - i) = 0 ∧ carry Y (K - i) = 0) ∨
  (Q i = 4 ∧ Z i = 14 ∧ Y i = 9 ∧ carry Z (K - i) = 1) ∨
  (Q i = 7 ∧ Z i = 17 ∧ Y i = 14 ∧
    carry Z (K - i) = 0 ∧ carry Y (K - i) = 1) ∨
  (Q i = 11 ∧ Z i = 1 ∧ Y i = 4 ∧
    carry Z (K - i) = 1 ∧ carry Y (K - i) = 0) ∨
  (Q i = 14 ∧ Z i = 4 ∧ Y i = 9 ∧ carry Z (K - i) = 0) ∨
  (Q i = 16 ∧ Z i = 6 ∧ Y i = 14 ∧
    carry Z (K - i) = 1 ∧ carry Y (K - i) = 1)

def TerminalExitCells (Q Z Y A : Nat → Nat) (K i : Nat) : Prop :=
  (Y i = 1 ∧ carry Y (K - i) = 1 ∧ A i = 4 ∧
    ((Q i = 0 ∧ Z i = 10 ∧ carry Z (K - i) = 1) ∨
      (Q i = 10 ∧ Z i = 0 ∧ carry Z (K - i) = 0))) ∨
  (Y i = 2 ∧ A i = 5 + carry Y (K - i) ∧
    ((Q i = 1 ∧ Z i = 11 ∧ carry Z (K - i) = 0) ∨
      (Q i = 10 ∧ Z i = 0 ∧ carry Z (K - i) = 1))) ∨
  (Y i = 3 ∧ A i = 7 + carry Y (K - i) ∧
    ((Q i = 1 ∧ Z i = 11 ∧ carry Z (K - i) = 1) ∨
      (Q i = 11 ∧ Z i = 1 ∧ carry Z (K - i) = 0))) ∨
  (Y i = 12 ∧ A i = 4 + carry Y (K - i) ∧
    ((Q i = 6 ∧ Z i = 16 ∧ carry Z (K - i) = 0) ∨
      (Q i = 15 ∧ Z i = 5 ∧ carry Z (K - i) = 1))) ∨
  (Y i = 13 ∧ A i = 6 + carry Y (K - i) ∧
    ((Q i = 6 ∧ Z i = 16 ∧ carry Z (K - i) = 1) ∨
      (Q i = 16 ∧ Z i = 6 ∧ carry Z (K - i) = 0))) ∨
  (Y i = 14 ∧ carry Y (K - i) = 0 ∧ A i = 8 ∧
    ((Q i = 7 ∧ Z i = 17 ∧ carry Z (K - i) = 0) ∨
      (Q i = 16 ∧ Z i = 6 ∧ carry Z (K - i) = 1)))

private theorem first_not_nine_local (G : Nat → Nat) (a n : Nat)
    (hstop : G (a+n)≠9) :
    ∃ j, a≤j ∧ j≤a+n ∧ G j≠9 ∧ (∀ k, a≤k → k<j → G k=9) := by
  induction n generalizing a with
  | zero =>
      refine ⟨a, by omega, by omega, ?_, ?_⟩
      · simpa only [Nat.add_zero] using hstop
      · intro k hk hk'; omega
  | succ n ih =>
      by_cases hfirst : G a=9
      · have hlast : G (a+1+n)≠9 := by
          have heq : a+1+n=a+(n+1) := by omega
          simpa only [heq] using hstop
        obtain ⟨j, hj0, hj1, hne, hprior⟩ := ih (a+1) hlast
        refine ⟨j, by omega, by omega, hne, ?_⟩
        intro k hk hk'
        by_cases heq : k=a
        · simpa only [heq] using hfirst
        · exact hprior k (by omega) hk'
      · exact ⟨a, by omega, by omega, hfirst, by intro k hk hk'; omega⟩

private theorem mixed_scalar_side (q l b c : Nat)
    (hq : q ≤ 18) (hc : c ≤ 1) (hMix : l + b = 1)
    (hBack : b = (q + c) / 10) (hDifferent : q ≠ 9) :
    (q ≤ 8 ∧ l = 1 ∧ b = 0) ∨ (10 ≤ q ∧ l = 0 ∧ b = 1) := by
  by_cases hSmall : q ≤ 8
  · have hb : b = 0 := by omega
    exact Or.inl ⟨hSmall, by omega, hb⟩
  · have hLarge : 10 ≤ q := by omega
    have hb : b = 1 := by omega
    exact Or.inr ⟨hLarge, by omega, hb⟩

/-- The first exit is chosen internally from an already supplied stop.
The old mixed walk, rather than another physical induction, transports
the SAME cut to it. The returned minimum is a column, not a new row. -/
theorem first_exit_transport
    (P Q Z Y A : Nat → Nat) (K a b : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (ha0 : 0 < a) (hab : a < b) (hb : b < K)
    (hCut : MixedNineCut Q Z Y K a) (hStart : Q a = 9)
    (hStop : Q b ≠ 9) :
    ∃ r, a < r ∧ r ≤ b ∧ Q r ≠ 9 ∧
      (∀ i, a ≤ i → i < r → Q i = 9) ∧
      MixedNineCut Q Z Y K r ∧ Q (r - 1) = 9 := by
  have hIndex : a + (b - a) = b := by omega
  have hLast : Q (a + (b - a)) ≠ 9 := by
    simpa only [hIndex] using hStop
  obtain ⟨r, har, hrb, hDifferent, hBefore⟩ :=
    first_not_nine_local Q a (b - a) hLast
  have hrb' : r ≤ b := by omega
  have har' : a < r := by
    by_cases heq : r = a
    · have hQr : Q r = 9 := by simpa only [heq] using hStart
      exact False.elim (hDifferent hQr)
    · omega
  have hWalk := mixed_nine_walk P Q Z Y A K a (r - a) hR ha0 hCut
    (by omega) (by
      intro i hai hir
      exact hBefore i hai (by omega))
  have hAt : MixedNineCut Q Z Y K r := by
    have heq : a + (r - a) = r := by omega
    simpa only [heq] using hWalk.1
  exact ⟨r, har', hrb', hDifferent, hBefore, hAt, hAt.previous⟩

/-- Complete physical carry relations at a non-nine exit of a mixed
cut. Q's inner reflected bit remains free; it is the actual bit of Q. -/
theorem first_exit_ports
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hi0 : 0 < i) (hi : i < K)
    (hCut : MixedNineCut Q Z Y K i) (hDifferent : Q i ≠ 9) :
    FirstExitPorts Q Z Y A K i := by
  have hQB := carry_bounded Q K hR.w_admissible.2.2.1
  have hZB := carry_bounded Z (K + 1) hR.z_admissible.2.2.1
  have hYB := carry_bounded Y (K + 1) hR.y_admissible.2.2.1
  have hQi := hQB (K - 1 - i) (by omega)
  have hZi := hZB (K - i) (by omega)
  have hYi := hYB (K - i) (by omega)
  have hQback := hQB (K - i) (by omega)
  have hYlow := hYB i (by omega)
  have hQbound := hR.w_admissible.2.2.1 i hi
  have hZbound := hR.z_admissible.2.2.1 i (by omega)
  have hYbound := hR.y_admissible.2.2.1 i (by omega)
  have tq := folded_carry_transition Q K i hi hR.w_admissible.2.2.2.1
  have tz := folded_carry_transition Z (K + 1) i (by omega)
    hR.z_admissible.2.2.2.1
  have ty := folded_carry_transition Y (K + 1) i (by omega)
    hR.y_admissible.2.2.2.1
  have hzBack : carry Z (K + 1 - i) =
      (Z i + carry Z (K - i)) / 10 := by
    simpa only [Nat.add_sub_cancel] using tz.2
  have hyBack : carry Y (K + 1 - i) =
      (Y i + carry Y (K - i)) / 10 := by
    simpa only [Nat.add_sub_cancel] using ty.2
  have hqPrev := (folded_carry_transition Q K (i - 1) (by omega)
    hR.w_admissible.2.2.2.1).2
  have hp0 : K - (i - 1) = K - i + 1 := by omega
  have hp1 : K - 1 - (i - 1) = K - i := by omega
  rw [hp0, hp1, hCut.previous] at hqPrev
  have hPrevBack : carry Q (K - i + 1) = carry Q (K - i) := by omega
  have hWZ := next_column_overflow_interior Q K i hi0 hi
    hR.w_admissible.2.2.2.1 hR.w_growth
  rw [hR.wz_columns i (by omega), hCut.previous, hPrevBack] at hWZ
  have hZY := next_column_no_overflow Z (K + 1) i (by omega)
    hR.z_admissible.2.2.2.1 hR.z_nongrowth
  have hYA := next_column_no_overflow Y (K + 1) i (by omega)
    hR.y_admissible.2.2.2.1 hR.y_nongrowth
  simp only [hR.zy_columns i (by omega), Nat.add_sub_cancel] at hZY
  simp only [hR.ya_columns i (by omega), Nat.add_sub_cancel] at hYA
  have hQside : QExitSide Q Z Y K i := by
    have hs := mixed_scalar_side (Q i) (carry Q i) (carry Q (K - i))
      (carry Q (K - 1 - i)) hQbound hQi hCut.q_ports tq.2 hDifferent
    rcases hs with hSmall | hLarge
    · rcases hSmall with ⟨hSmall, hLow, hBack⟩
      have hNext : carry Q (i + 1) = 0 := by
        have ht := tq.1
        omega
      have hZ : Z i = Q i + 10 := by omega
      have hZback : carry Z (K + 1 - i) = 1 := by omega
      have hZlow : carry Z i = 0 := by
        have hm := hCut.z_ports
        omega
      have hZnext : carry Z (i + 1) = 1 := by
        have ht := tz.1
        omega
      have hY : Y i = 2 * Q i + carry Z (K - i) := by omega
      exact Or.inl ⟨hSmall, hLow, hBack, hNext, hZ,
        hZlow, hZback, hZnext, hY⟩
    · rcases hLarge with ⟨hLarge, hLow, hBack⟩
      have hNext : carry Q (i + 1) = 1 := by
        have ht := tq.1
        omega
      have hZ : Z i + 10 = Q i := by omega
      have hZback : carry Z (K + 1 - i) = 0 := by omega
      have hZlow : carry Z i = 1 := by
        have hm := hCut.z_ports
        omega
      have hZnext : carry Z (i + 1) = 0 := by
        have ht := tz.1
        omega
      have hY : Y i = 2 * Z i + 1 + carry Z (K - i) := by omega
      exact Or.inr ⟨hLarge, hQbound, hLow, hBack, hNext, hZ,
        hZlow, hZback, hZnext, hY⟩
  have hYside : YExitSide Y A K i := by
    clear hQside
    by_cases hNine : Y i = 9
    · have hNext : carry Y (i + 1) = carry Y i := by
        have ht := ty.1
        omega
      have hInner : carry Y (K - i) = carry Y (K + 1 - i) := by omega
      have hA : A i = 9 := by
        have hm := hCut.y_ports
        omega
      exact Or.inr (Or.inl ⟨hNine, hCut.y_ports, hNext, hInner, hA⟩)
    · have hs := mixed_scalar_side (Y i) (carry Y i)
        (carry Y (K + 1 - i)) (carry Y (K - i))
        hYbound hYi hCut.y_ports hyBack hNine
      rcases hs with hSmall | hLarge
      · rcases hSmall with ⟨hSmall, hLow, hBack⟩
        have hNext : carry Y (i + 1) = 0 := by
          have ht := ty.1
          omega
        have hA : A i = 2 * Y i + 1 + carry Y (K - i) := by omega
        exact Or.inl ⟨hSmall, hLow, hBack, hNext, hA⟩
      · rcases hLarge with ⟨hLarge, hLow, hBack⟩
        have hNext : carry Y (i + 1) = 1 := by
          have ht := ty.1
          omega
        have hA : A i + 20 = 2 * Y i + carry Y (K - i) := by omega
        exact Or.inr (Or.inr ⟨hLarge, hYbound, hLow, hBack, hNext, hA⟩)
  exact ⟨hDifferent, hQi, hZi, hYi, hQside, hYside⟩
/-- An exit strictly inside the old A-nine band has six correlated
coefficient triples. At least one Z/Y carry pair becomes equal after
the exit, so the three mixed carry pairs cannot all persist. -/
theorem interior_exit_correlations
    (Q Z Y A : Nat → Nat) (K i : Nat)
    (hPorts : FirstExitPorts Q Z Y A K i) (hA : A i = 9) :
    InteriorExitCells Q Z Y K i ∧
      (carry Z (i + 1) = carry Z (K - i) ∨
        carry Y (i + 1) = carry Y (K - i)) := by
  have hZi := hPorts.z_inner_bit
  have hYi := hPorts.y_inner_bit
  rcases hPorts.q_side with hSmall | hLarge
  · rcases hSmall with ⟨hQ8, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, hZN, hY⟩
    rcases hPorts.y_side with hLow | hNine | hHigh
    · rcases hLow with ⟨hY8, _hYL, _hYB, hYN, hEq⟩
      refine ⟨Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩, Or.inr ?_⟩ <;> omega
    · rcases hNine with ⟨hY9, _hMix, _hYN, _hYI, _hA9⟩
      refine ⟨Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩), Or.inl ?_⟩ <;> omega
    · rcases hHigh with ⟨hY10, hY18, _hYL, _hYB, hYN, hEq⟩
      refine ⟨Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩)),
        Or.inr ?_⟩ <;> omega
  · rcases hLarge with ⟨hQ10, hQ18, _hQL, _hQB, _hQN, hZ,
      _hZL, _hZB, hZN, hY⟩
    rcases hPorts.y_side with hLow | hNine | hHigh
    · rcases hLow with ⟨hY8, _hYL, _hYB, hYN, hEq⟩
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩))),
        Or.inr ?_⟩ <;> omega
    · rcases hNine with ⟨hY9, _hMix, _hYN, _hYI, _hA9⟩
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)))),
        Or.inl ?_⟩ <;> omega
    · rcases hHigh with ⟨hY10, hY18, _hYL, _hYB, hYN, hEq⟩
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩)))),
        Or.inr ?_⟩ <;> omega

/-- The old A-departure bound keeps twelve correlated boundary cells.
The true Y inner bit remains free exactly where the output formula
allows both values; Q's inner reflected bit is still not selected. -/
theorem terminal_exit_correlations
    (Q Z Y A : Nat → Nat) (K i : Nat)
    (hPorts : FirstExitPorts Q Z Y A K i)
    (hA4 : 4 ≤ A i) (hA8 : A i ≤ 8) :
    TerminalExitCells Q Z Y A K i := by
  have hZi := hPorts.z_inner_bit
  have hYi := hPorts.y_inner_bit
  rcases hPorts.y_side with hLow | hNine | hHigh
  · rcases hLow with ⟨hY8, _hYL, _hYB, _hYN, hEq⟩
    have hCases : Y i = 1 ∨ Y i = 2 ∨ Y i = 3 := by omega
    rcases hCases with hY1 | hY2 | hY3
    · rcases hPorts.q_side with hSmall | hLarge
      · rcases hSmall with ⟨hQ8, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inl ⟨hY1, ?_, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩ <;> omega
      · rcases hLarge with ⟨hQ10, hQ18, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inl ⟨hY1, ?_, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩ <;> omega
    · rcases hPorts.q_side with hSmall | hLarge
      · rcases hSmall with ⟨hQ8, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inr (Or.inl ⟨hY2, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩) <;> omega
      · rcases hLarge with ⟨hQ10, hQ18, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inr (Or.inl ⟨hY2, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩) <;> omega
    · rcases hPorts.q_side with hSmall | hLarge
      · rcases hSmall with ⟨hQ8, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inr (Or.inr (Or.inl ⟨hY3, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩)) <;> omega
      · rcases hLarge with ⟨hQ10, hQ18, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inr (Or.inr (Or.inl ⟨hY3, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩)) <;> omega
  · rcases hNine with ⟨_hY9, _hMix, _hYN, _hYI, hA9⟩
    omega
  · rcases hHigh with ⟨hY10, hY18, _hYL, _hYB, _hYN, hEq⟩
    have hCases : Y i = 12 ∨ Y i = 13 ∨ Y i = 14 := by omega
    rcases hCases with hY12 | hY13 | hY14
    · rcases hPorts.q_side with hSmall | hLarge
      · rcases hSmall with ⟨hQ8, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hY12, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩))) <;> omega
      · rcases hLarge with ⟨hQ10, hQ18, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hY12, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩))) <;> omega
    · rcases hPorts.q_side with hSmall | hLarge
      · rcases hSmall with ⟨hQ8, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hY13, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩)))) <;> omega
      · rcases hLarge with ⟨hQ10, hQ18, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hY13, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩)))) <;> omega
    · rcases hPorts.q_side with hSmall | hLarge
      · rcases hSmall with ⟨hQ8, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hY14, ?_, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩)))) <;> omega
      · rcases hLarge with ⟨hQ10, hQ18, _hQL, _hQB, _hQN, hZ, _hZL, _hZB, _hZN, hY⟩
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hY14, ?_, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩)))) <;> omega

#print axioms first_exit_transport
#print axioms first_exit_ports
#print axioms interior_exit_correlations
#print axioms terminal_exit_correlations
#print axioms QExitSide
#print axioms YExitSide
#print axioms FirstExitPorts
#print axioms InteriorExitCells
#print axioms TerminalExitCells

end Direct196Nongrowth.KFourUnitFourFirstMixedExitCore
