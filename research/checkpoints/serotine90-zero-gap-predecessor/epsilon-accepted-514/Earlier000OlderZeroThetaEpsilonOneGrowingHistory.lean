import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth
import P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete epsilon1 fixed-fifth result and its SAME H.
Attach the complete canonical growing P history to that exact H. -/
namespace P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth
open P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem actual_zero_theta_epsilon_one_growing_history
    (t L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hPorts : SixNineZeroThetaGrowingPorts (columnSum d L) L 1) :
    (((SixNineZeroThetaGrowingPorts (columnSum d L) L 1 ∧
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
        SevenElevenElevenThirteenFiveGrowingPorts (columnSum p J) J := by
  have hOld := actual_zero_theta_epsilon_one_fixed_fifth t L d hL hd hPorts
  have hKeep := hOld
  obtain ⟨e,K,hC0,hLast,hLow5,hG5,hno5,hH5⟩ := hOld.2
  have hFixed : ((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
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
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5] :=
    ⟨hC0,hLast,hLow5,hG5,hno5,hH5⟩
  have hCanonicalH := hC0.1.1
  have hKL := hC0.1.2.1
  obtain ⟨p,J,hp,ha,hJK,hJ5,hWidth,hMap,hCarry,hNewPorts⟩ :=
    actual_seven_eleven_eleven_thirteen_five_growing_predecessor
      (t-1) K e (by omega) hCanonicalH hH5
  have hCanonicalP : Canonical (orbit 196 (t-2)) p J := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hp
  exact ⟨hKeep,e,K,hFixed,p,J,hCanonicalP,ha,hJK,hJ5,hWidth,hMap,hCarry,hNewPorts⟩

#print axioms actual_zero_theta_epsilon_one_growing_history
end P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneGrowingHistory
