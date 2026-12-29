import P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
Retain the complete14-clause physical parent under its unchanged12 inputs.
The conditional fifth-column conclusion uses the SAME supplied q and epsilon.
The accepted simultaneous-zero-carry theorem supplies the carry exchange;
no generic zero inverse or finite enumeration is repeated.
-/
namespace P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- The two epsilon cases share the SAME next ordinary 和 reflected carries. -/
def ZeroFifthIncomingPorts (q : Nat → Nat) (L epsilon : Nat) : Prop :=
    q 4 + epsilon = 10 ∧ carry q 5 = 1 ∧ carry q (L - 5) = epsilon ∧
      ((epsilon = 0 ∧ q 4 = 10) ∨ (epsilon = 1 ∧ q 4 = 9))

private theorem fifth_active (L : Nat) (hL : 5 ≤ L) : 4 < L := by omega

private theorem zero_fifth_cases (u epsilon : Nat)
    (hepsilon : epsilon ≤ 1) (hSum : u + epsilon = 10) :
    (epsilon = 0 ∧ u = 10) ∨ (epsilon = 1 ∧ u = 9) := by omega

private theorem ports_from_zero (q : Nat → Nat) (L epsilon : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L) (hepsilon : epsilon ≤ 1)
    (hFlat : carry q L = 0) (hLow : carry q 4 = epsilon)
    (hBack : carry q (L - 4) = 1) (hZero : nextColumns q L 4 = 0) :
    ZeroFifthIncomingPorts q L epsilon := by
  obtain ⟨hOut, hReverseOut⟩ :=
    DecimalZeroGap.next_zero_no_overflow q L 4 hFlat hZero
  have hSwap := DecimalZeroGap.simultaneous_zero_carries
    q L 4 ha (fifth_active L hL) hOut hReverseOut
  have hLow5 : carry q 5 = 1 := by
    simpa only [DecimalZeroGap.backCarry, Nat.reduceAdd, hBack] using hSwap.1
  have hBack5 : carry q (L - 5) = epsilon := by
    simpa only [DecimalZeroGap.backCarry, Nat.reduceAdd, hLow] using hSwap.2.symm
  have hSum : q 4 + epsilon = 10 := by
    simpa only [Nat.reduceAdd, hOut, hLow, hLow5, Nat.mul_one, Nat.zero_add]
      using (column_equation q 4).symm
  exact ⟨hSum, hLow5, hBack5, zero_fifth_cases (q 4) epsilon hepsilon hSum⟩

theorem twelve_eighteen_zero_fifth_inverse
    (q : Nat → Nat) (L epsilon theta : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hepsilon : epsilon ≤ 1) (htheta : theta ≤ 1)
    (h0 : nextColumns q L 0 = 12)
    (h1 : nextColumns q L 1 = 18)
    (h2 : nextColumns q L 2 = 6+9*epsilon)
    (h3 : nextColumns q L 3 = 3+9*theta) :
    (carry q L = 0 ∧ nextWidth q L = L ∧
      q 0 = 6 ∧ q 1 = 9 ∧ q 2 = 3+4*epsilon ∧
      q 3 = 1+5*theta+10*epsilon ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      carry q 4 = epsilon ∧
      carry q (L-1) = 0 ∧ carry q (L-2) = 0 ∧
      carry q (L-3) = epsilon ∧ carry q (L-4) = 1-theta) ∧
    (5 ≤ L → theta = 0 → nextColumns q L 4 = 0 →
      ZeroFifthIncomingPorts q L epsilon) := by
  have hOld := twelve_eighteen_six_fourth_inverse
    q L epsilon theta ha hL hepsilon htheta h0 h1 h2 h3
  refine ⟨hOld, ?_⟩
  intro hL5 hTheta hZero
  obtain ⟨hFlat, _hWidth, _hq0, _hq1, _hq2, _hq3,
    _hl1, _hl2, _hl3, hLow4, _hb1, _hb2, _hb3, hBack4⟩ := hOld
  have hBack : carry q (L - 4) = 1 := by
    simpa only [hTheta, Nat.sub_zero] using hBack4
  exact ports_from_zero q L epsilon ha hL5 hepsilon hFlat hLow4 hBack hZero

#print axioms twelve_eighteen_zero_fifth_inverse
end P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw
