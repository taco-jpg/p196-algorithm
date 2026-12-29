import P196.Direct196Nongrowth.Earlier000OlderFifteenFourActual
import P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing

/-! SOURCE_ONLY_UNCOMPILED.
Apply the actual fifteen-four selector to the SAME epsilon1 G witness.
The whole raw growing profile and every predecessor map remain present. -/
namespace P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Actual196FourteenSourceNineReturnSlice (prefix_three prefix_four)
open P196.Direct196Nongrowth.Earlier000OlderFifteenFourActual
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem actual_zero_theta_epsilon_one_leading_zero_bits
    (t L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hPorts : SixNineZeroThetaGrowingPorts (columnSum d L) L 1) :
    SixNineZeroThetaGrowingPorts (columnSum d L) L 1 ∧
    DecimalDigits.carry (columnSum d L) (L-1) = 0 ∧
    DecimalDigits.carry (columnSum d L) (L-2) = 0 ∧
    DecimalDigits.carry (columnSum d L) 2 = 0 ∧
    DecimalDigits.carry (columnSum d L) 3 = 0 ∧
    wordPrefix (columnSum d L) 3 = [15,3,4] ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
      wordPrefix (columnSum e K) 3 = [7,11,11] := by
  have hKeep := hPorts
  let q := columnSum d L
  have hAd : Admissible L q := canonical_admissible _ _ _ hd
  have hBack1 := DecimalDigits.carry_bounded q L hAd.2.2.1 (L-1) (Nat.sub_le L 1)
  have hBack2 := DecimalDigits.carry_bounded q L hAd.2.2.1 (L-2) (Nat.sub_le L 2)
  have h0 : q 0 = 15 := hPorts.1
  have h1 : q 1 = 3+9*DecimalDigits.carry q (L-1) := hPorts.2.2.1
  have hLow2 : DecimalDigits.carry q 2 = DecimalDigits.carry q (L-1) :=
    hPorts.2.2.2.1
  have hThird : q 2 = 4+9*DecimalDigits.carry q (L-2) ∧
      DecimalDigits.carry q 3 = DecimalDigits.carry q (L-2) := by
    rcases hPorts.2.2.2.2 with hZero | hOne
    · have hBad := hZero.1
      omega
    · exact ⟨hOne.2.1,hOne.2.2.1⟩
  have hp : wordPrefix q 4 =
      [15,3+9*DecimalDigits.carry q (L-1),
        4+9*DecimalDigits.carry q (L-2),q 3] := by
    rw [prefix_four,h0,h1,hThird.1]
  obtain ⟨hFirst,hSecond,e,K,he,hKL,hwidth,hcols,hzero,hno,hPrefixH⟩ :=
    actual_fifteen_four_family_zero_bits t L
      (DecimalDigits.carry q (L-1)) (DecimalDigits.carry q (L-2))
      (q 3) d hL (by omega) (by omega) hd hp
  have hPrefixG : wordPrefix q 3 = [15,3,4] := by
    simp only [prefix_three,h0,h1,hThird.1,hFirst,hSecond,Nat.mul_zero,Nat.add_zero]
  have hLow3 := hThird.2
  refine ⟨hKeep,hFirst,hSecond,?_,?_,hPrefixG,e,K,he,hKL,hwidth,hcols,hzero,?_,hPrefixH⟩
  · change DecimalDigits.carry q 2 = 0
    omega
  · change DecimalDigits.carry q 3 = 0
    omega
  · simpa only [hFirst,hSecond,Nat.mul_zero,Nat.add_zero] using hno

#print axioms actual_zero_theta_epsilon_one_leading_zero_bits
end P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneActual
