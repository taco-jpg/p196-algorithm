import P196.Actual196OneGrowthFirstHitGrowingZero

/-!
An isolated output nine in the original one-growth first-hit source has
an exact nongrowing preimage: the same three earlier columns are
zero/four/ten or ten/four/zero. The carries are those of that same word.
The existing growing-preimage exclusion is reused without strengthening
the original FirstHitSegment. This does not exclude the remaining
nongrowing family or assert a conclusion about Decimal196.
-/
namespace Actual196OneGrowthFirstHitIsolatedNinePreimage

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge DecimalZeroGap
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage Actual196OneGrowthFirstHitGrowingZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

/-- Restrict index arithmetic to its two natural-number hypotheses. -/
private theorem interior_indices (K i : Nat) (h0 : 0 < i) (h1 : i + 1 < K) :
    i - 1 < K ∧ i < K ∧ i - 1 ≤ K ∧ i ≤ K ∧
      i + 1 ≤ K ∧ i + 2 ≤ K ∧ i - 1 + 1 = i ∧ i + 1 + 1 = i + 2 := by
  omega

/-- The isolated-nine conclusion follows from nine scalar variables and
the exact four column balances; no orbit or word definitions enter omega. -/
private theorem isolated_nine_arithmetic
    (x y z a b c d r s : Nat)
    (hb : b ≤ 1) (hd : d ≤ 1)
    (hx : 10 * b = x + a) (hz : 10 * d = z + c)
    (hlow : r + 10 * c = y + b)
    (hhigh : s + 10 * a = y + d) (hsum : r + s = 9) :
    y = 4 ∧ a = 0 ∧ c = 0 ∧
      ((x = 0 ∧ z = 10 ∧ b = 0 ∧ d = 1) ∨
       (x = 10 ∧ z = 0 ∧ b = 1 ∧ d = 0)) := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hdCases : d = 0 ∨ d = 1 := by omega
  rcases hbCases with hbZero | hbOne <;> rcases hdCases with hdZero | hdOne
  · omega
  · refine ⟨?_, ?_, ?_, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩ <;> omega
  · refine ⟨?_, ?_, ?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩ <;> omega
  · omega

/-- Both orientations retain their actual low-side carry values. -/
def IsolatedNineSource (q : Nat → Nat) (i : Nat) : Prop :=
  q i = 4 ∧ carry q (i - 1) = 0 ∧ carry q (i + 1) = 0 ∧
  ((q (i - 1) = 0 ∧ q (i + 1) = 10 ∧
      carry q i = 0 ∧ carry q (i + 2) = 1) ∨
   (q (i - 1) = 10 ∧ q (i + 1) = 0 ∧
      carry q i = 1 ∧ carry q (i + 2) = 0))

/-- The two zero outputs interchange the original carries. Their exact
column equations and the middle sum nine force the two displayed triples. -/
theorem nongrowing_isolated_nine_source (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hc : carry q K = 0)
    (hi0 : 0 < i) (hi1 : i + 1 < K)
    (hleft : nextColumns q K (i - 1) = 0)
    (hmiddle : nextColumns q K i = 9)
    (hright : nextColumns q K (i + 1) = 0) :
    IsolatedNineSource q i := by
  obtain ⟨hprevlt, hilt, _hprevle, _hile, _hnextle, hafterle,
      hidxleft, hidxright⟩ := interior_indices K i hi0 hi1
  have hzleft := next_zero_no_overflow q K (i - 1) hc hleft
  have hzright := next_zero_no_overflow q K (i + 1) hc hright
  have hsleft := simultaneous_zero_carries q K (i - 1) ha
    hprevlt hzleft.1 hzleft.2
  have hsright := simultaneous_zero_carries q K (i + 1) ha
    hi1 hzright.1 hzright.2
  have hprev := column_equation q (i - 1)
  have hnext := column_equation q (i + 1)
  have hlow := column_equation q i
  have hhigh := back_column_equation q K i ha.2.2.2.1 hilt
  rw [hidxleft] at hsleft hprev
  rw [hidxright] at hsright hnext
  rw [hzleft.1] at hprev
  rw [hzright.1] at hnext
  rw [← hsleft.2, ← hsright.1] at hhigh
  have hsum : output q i + backOutput q K i = 9 := by
    simpa only [nextColumns, hc, if_true, columnSum, reflected, backOutput] using hmiddle
  have hblow := carry_bounded q K ha.2.2.1 i (Nat.le_of_lt hilt)
  have hbafter := carry_bounded q K ha.2.2.1 (i + 2) hafterle
  exact isolated_nine_arithmetic (q (i - 1)) (q i) (q (i + 1))
    (carry q (i - 1)) (carry q i) (carry q (i + 1)) (carry q (i + 2))
    (output q i) (backOutput q K i) hblow hbafter
    (by simpa only [Nat.zero_add] using hprev)
    (by simpa only [Nat.zero_add] using hnext) hlow hhigh hsum

/-- Keep the complete original first-hit predecessor and its same canonical
digits, width, full map and nongrowing mode beside the new source shape. -/
theorem first_hit_k1_isolated_nine_source
    (t W L i : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) (hi0 : 0 < i) (hi1 : i + 1 < W)
    (hleft : columnSum g W (i - 1) = 0)
    (hmiddle : columnSum g W i = 9)
    (hright : columnSum g W (i + 1) = 0) :
    ∃ p K, IncomingPredecessor t W L g d p K ∧
      NongrowingEarlier W K p g ∧ IsolatedNineSource (columnSum p K) i := by
  obtain ⟨p, K, h, hn⟩ :=
    first_hit_k1_isolated_nine_predecessor_nongrowing t W L i g d
      hseg hi0 hi1 hleft hmiddle hright
  have hi : i < W := Nat.lt_trans (Nat.lt_succ_self i) hi1
  have hprev : i - 1 < W := Nat.lt_of_le_of_lt (Nat.sub_le i 1) hi
  have hiK : i + 1 < K := by simpa only [hn.width] using hi1
  refine ⟨p, K, h, hn, ?_⟩
  exact nongrowing_isolated_nine_source (columnSum p K) K i
    (canonical_admissible _ _ _ h.earlier) hn.mode hi0 hiK
    ((h.columns (i - 1) hprev).trans hleft)
    ((h.columns i hi).trans hmiddle)
    ((h.columns (i + 1) hi1).trans hright)

#print axioms nongrowing_isolated_nine_source
#print axioms first_hit_k1_isolated_nine_source

end Actual196OneGrowthFirstHitIsolatedNinePreimage
