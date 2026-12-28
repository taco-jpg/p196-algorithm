import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
Growing prefix transport for the SAME physical source [11,2,7] with a
fourth coefficient at least ten. This supplies the original U2fifteen,
U3eleven continuation: its current G3 is at least fourteen.
No first-hit, seed, further-growth or future-guard premise is introduced.
-/
namespace P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem growing_eleven_two_seven_high_prefix
    (g : Nat → Nat) (W : Nat)
    (hg : Admissible W g) (hRoom : 4 ≤ W)
    (hGrow : carry g W = 1)
    (hPrefix : g 0 = 11 ∧ g 1 = 2 ∧ g 2 = 7)
    (hHigh : 10 ≤ g 3) :
    nextColumns g W 0 = 2 ∧
    nextColumns g W 1 = 4 ∧
    nextColumns g W 2 = 9 ∧
    nextColumns g W 3 + 2 = g 3 := by
  have hLow1 : carry g 1 = 1 := by
    change (g 0 + 0) / 10 = 1
    rw [hPrefix.1]
  have hLow2 : carry g 2 = 0 := by
    change (g 1 + carry g 1) / 10 = 0
    rw [hPrefix.2.1, hLow1]
  have hLow3 : carry g 3 = 0 := by
    change (g 2 + carry g 2) / 10 = 0
    rw [hPrefix.2.2, hLow2]
  have hBound3 := hg.2.2.1 3 (by omega : 3 < W)
  have hLow4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hLow3, Nat.add_zero]
    omega
  have hInner4 := carry_bounded g W hg.2.2.1 (W - 4) (Nat.sub_le _ _)
  have hIndex3 : W - 1 - 3 = W - 4 := by omega
  have hBackEq3 := (folded_carry_transition g W 3 (by omega) hg.2.2.2.1).2
  rw [hIndex3] at hBackEq3
  have hBack3 : carry g (W - 3) = 1 := by omega
  have hIndex2 : W - 1 - 2 = W - 3 := by omega
  have hBackEq2 := (folded_carry_transition g W 2 (by omega) hg.2.2.2.1).2
  rw [hIndex2, hPrefix.2.2, hBack3] at hBackEq2
  have hBack2 : carry g (W - 2) = 0 := by simpa using hBackEq2
  have hIndex1 : W - 1 - 1 = W - 2 := by omega
  have hBackEq1 := (folded_carry_transition g W 1 (by omega) hg.2.2.2.1).2
  rw [hIndex1, hPrefix.2.1, hBack2] at hBackEq1
  have hBack1 : carry g (W - 1) = 0 := by simpa using hBackEq1
  have hOuter := next_column_overflow_outer g W (by omega) hGrow
  rw [hLow1, hPrefix.1] at hOuter
  have hE0 : nextColumns g W 0 = 2 := by omega
  have hE1raw := next_column_overflow_interior g W 1 (by decide)
    (by omega) hg.2.2.2.1 hGrow
  have hLast : W - 1 + 1 = W := by omega
  simp only [Nat.sub_self, hLast, hLow1, hLow2, hGrow,
    hBack1, hPrefix.1, hPrefix.2.1] at hE1raw
  have hE1 : nextColumns g W 1 = 4 := by omega
  have hE2raw := next_column_overflow_interior g W 2 (by decide)
    (by omega) hg.2.2.2.1 hGrow
  have hBefore2 : W - 2 + 1 = W - 1 := by omega
  simp only [hBefore2, hLow2, hLow3, hBack1, hBack2,
    hPrefix.2.1, hPrefix.2.2] at hE2raw
  have hE2 : nextColumns g W 2 = 9 := by omega
  have hE3raw := next_column_overflow_interior g W 3 (by decide)
    (by omega) hg.2.2.2.1 hGrow
  have hBefore3 : W - 3 + 1 = W - 2 := by omega
  simp only [hBefore3, hLow3, hLow4, hBack2, hBack3,
    hPrefix.2.2] at hE3raw
  have hE3 : nextColumns g W 3 + 2 = g 3 := by omega
  exact ⟨hE0,hE1,hE2,hE3⟩

#print axioms growing_eleven_two_seven_high_prefix
end P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix
