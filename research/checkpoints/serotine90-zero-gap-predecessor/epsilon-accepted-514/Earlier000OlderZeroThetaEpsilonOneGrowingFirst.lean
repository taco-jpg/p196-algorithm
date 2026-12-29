import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneGrowingHistory
import P196.Direct196Overflow.BForbiddenEightTwoPair

/-! SOURCE_ONLY_UNCOMPILED.
Optional accepted164 consumer. The growing-P supplier remains independent
of this extra accepted provider. Retain the whole H/P history on the SAME rows. -/
namespace P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneGrowingFirst
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open _root_.Direct196Overflow.BForbiddenEightTwoPair (actual_sixteen_family_first_bit_one)
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneGrowingHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Consume the accepted sixteen-four exclusion on the supplied actual P. -/
theorem actual_sixteen_growing_profile_first_bit
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hPorts : SevenElevenElevenThirteenFiveGrowingPorts (columnSum d L) L) :
    SevenElevenElevenThirteenFiveGrowingPorts (columnSum d L) L ∧
    carry (columnSum d L) (L-1) = 1 ∧ carry (columnSum d L) 2 = 1 ∧
    wordPrefix (columnSum d L) 5 =
      [16,13,7+9*carry (columnSum d L) (L-2),15,9] := by
  have hKeep := hPorts
  obtain ⟨hPrefix,_hLow1,hBound,_hBound2,hLow2,_hLow3,_hBack3,
    _hLow4,_hBack4,_hLow5,_hBack5⟩ := hPorts
  have hTriple : wordPrefix (columnSum d L) 3 =
      [16,4+9*carry (columnSum d L) (L-1),7+9*carry (columnSum d L) (L-2)] := by
    have hh := congrArg (fun xs : List Nat => xs.take 3) hPrefix
    change wordPrefix (columnSum d L) 3 =
      [16,4+9*carry (columnSum d L) (L-1),7+9*carry (columnSum d L) (L-2)] at hh
    exact hh
  have hFirst : carry (columnSum d L) (L-1) = 1 :=
    actual_sixteen_family_first_bit_one
      t L (carry (columnSum d L) (L-1)) (7+9*carry (columnSum d L) (L-2))
      d (by omega) (by omega) hd hTriple
  refine ⟨hKeep,hFirst,hLow2.trans hFirst,?_⟩
  simpa only [hFirst,Nat.mul_one] using hPrefix

/-- Preserve the entire epsilon1 history and select the SAME P first bit. -/
theorem actual_zero_theta_epsilon_one_growing_first_bit
    (t L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hPorts : SixNineZeroThetaGrowingPorts (columnSum d L) L 1) :
    ((((SixNineZeroThetaGrowingPorts (columnSum d L) L 1 ∧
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
      wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
    ∃ e K,
      (Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
    ∃ e K,
      ((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5]) ∧
    ∃ e K,
      (((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5]) ∧
      ∃ p J, Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
        carry (columnSum p J) J = 1 ∧
        SevenElevenElevenThirteenFiveGrowingPorts (columnSum p J) J) ∧
    ∃ e K,
      (((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        NoOverflow [15,3,4,columnSum d L 3] (wordPrefix (columnSum e K) 4) 0 0 ∧
        wordPrefix (columnSum e K) 3 = [7,11,11]) ∧
      DecimalDigits.carry (columnSum d L) (L-3) = 0 ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 ∧
      wordPrefix (columnSum d L) 5 =
        [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)] ∧
      NoOverflow [15,3,4,7,2+9*DecimalDigits.carry (columnSum d L) (L-4)]
        (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 =
        [7,11,11,13,5*DecimalDigits.carry (columnSum d L) (L-4)]) ∧
      DecimalDigits.carry (columnSum d L) (L-4) = 1 ∧
      DecimalDigits.carry (columnSum d L) 5 = 1 ∧
      wordPrefix (columnSum d L) 5 = [15,3,4,7,11] ∧
      NoOverflow [15,3,4,7,11] (wordPrefix (columnSum e K) 5) 0 0 ∧
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5]) ∧
      ∃ p J,
        (Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
        carry (columnSum p J) J = 1 ∧
        SevenElevenElevenThirteenFiveGrowingPorts (columnSum p J) J) ∧
        carry (columnSum p J) (J-1) = 1 ∧ carry (columnSum p J) 2 = 1 ∧
        wordPrefix (columnSum p J) 5 =
          [16,13,7+9*carry (columnSum p J) (J-2),15,9] := by
  have hOld := actual_zero_theta_epsilon_one_growing_history t L d hL hd hPorts
  have hKeep := hOld
  obtain ⟨e,K,hFixed,p,J,hP⟩ := hOld.2
  have hPKeep := hP
  obtain ⟨hCanonicalP,_ha,hJK,hJ5,_hWidth,_hMap,_hCarry,hPPorts⟩ := hP
  have hSelected := actual_sixteen_growing_profile_first_bit
    (t-2) J p hJ5 hCanonicalP hPPorts
  exact ⟨hKeep,e,K,hFixed,p,J,hPKeep,hSelected.2.1,hSelected.2.2.1,hSelected.2.2.2⟩

#print axioms actual_sixteen_growing_profile_first_bit
#print axioms actual_zero_theta_epsilon_one_growing_first_bit
end P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneGrowingFirst
