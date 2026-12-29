import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFlatHistory
import P196.Direct196Nongrowth.Earlier000EightSixFiveFlat

/-! SOURCE_ONLY_UNCOMPILED.
Attach R to the SAME Q, preserving the complete original six-input epsilon1
history and every selected H/P/Q witness body. -/
namespace P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFlatRHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000SevenElevenElevenThirteenFiveGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFlatHistory
open P196.Direct196Nongrowth.Earlier000EightSixFiveFlat
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem actual_zero_theta_epsilon_one_flat_R_history
    (t L : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hPorts : SixNineZeroThetaGrowingPorts (columnSum d L) L 1) :
    ((((((SixNineZeroThetaGrowingPorts (columnSum d L) L 1 ∧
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
          [16,13,7+9*carry (columnSum p J) (J-2),15,9]) ∧
    ∃ e K,
      ((((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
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
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5])) ∧
      ∃ p J,
        ((Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
        carry (columnSum p J) J = 1 ∧
        SevenElevenElevenThirteenFiveGrowingPorts (columnSum p J) J) ∧
        carry (columnSum p J) (J-1) = 1 ∧ carry (columnSum p J) 2 = 1 ∧
        wordPrefix (columnSum p J) 5 =
          [16,13,7+9*carry (columnSum p J) (J-2),15,9]) ∧
        ∃ q N, Canonical (orbit 196 (t-3)) q N ∧
      Admissible N (columnSum q N) ∧ N = J ∧ 5 ≤ N ∧
      nextWidth (columnSum q N) N = J ∧
      (∀ i, i < J → nextColumns (columnSum q N) N i = columnSum p J i) ∧
      carry (columnSum q N) N = 0 ∧
      NoOverflow [16,13,7+9*carry (columnSum p J) (J-2),15,9] (wordPrefix (columnSum q N) 5) 0 0 ∧
      ((carry (columnSum p J) (J-2) = 0 ∧
        (wordPrefix (columnSum q N) 5 = [8,6,13,17,4] ∨
         wordPrefix (columnSum q N) 5 = [8,6,13,17,9])) ∨
       (carry (columnSum p J) (J-2) = 1 ∧ wordPrefix (columnSum q N) 5 = [8,6,18,7,4]))) ∧
    ∃ e K,
      (((((Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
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
      wordPrefix (columnSum e K) 5 = [7,11,11,13,5]))) ∧
      ∃ p J,
        (((Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum e K i) ∧
        carry (columnSum p J) J = 1 ∧
        SevenElevenElevenThirteenFiveGrowingPorts (columnSum p J) J) ∧
        carry (columnSum p J) (J-1) = 1 ∧ carry (columnSum p J) 2 = 1 ∧
        wordPrefix (columnSum p J) 5 =
          [16,13,7+9*carry (columnSum p J) (J-2),15,9])) ∧
        ∃ q N,
          (Canonical (orbit 196 (t-3)) q N ∧
      Admissible N (columnSum q N) ∧ N = J ∧ 5 ≤ N ∧
      nextWidth (columnSum q N) N = J ∧
      (∀ i, i < J → nextColumns (columnSum q N) N i = columnSum p J i) ∧
      carry (columnSum q N) N = 0 ∧
      NoOverflow [16,13,7+9*carry (columnSum p J) (J-2),15,9] (wordPrefix (columnSum q N) 5) 0 0 ∧
      ((carry (columnSum p J) (J-2) = 0 ∧
        (wordPrefix (columnSum q N) 5 = [8,6,13,17,4] ∨
         wordPrefix (columnSum q N) 5 = [8,6,13,17,9])) ∨
       (carry (columnSum p J) (J-2) = 1 ∧ wordPrefix (columnSum q N) 5 = [8,6,18,7,4]))) ∧
          ∃ r I, Canonical (orbit 196 (t-4)) r I ∧
      Admissible I (columnSum r I) ∧ I = N ∧ 5 ≤ I ∧
      nextWidth (columnSum r I) I = N ∧
      (∀ i, i < N → nextColumns (columnSum r I) I i = columnSum q N i) ∧
      carry (columnSum r I) I = 0 ∧
      NoOverflow (wordPrefix (columnSum q N) 5) (wordPrefix (columnSum r I) 5) 0 0 ∧
      EightSixFiveIncomingPorts (columnSum r I) I (wordPrefix (columnSum q N) 5) := by
  have hOld := actual_zero_theta_epsilon_one_flat_history t L d hL hd hPorts
  have hKeep := hOld
  obtain ⟨e,K,hFixed,p,J,hP,q,N,hQ⟩ := hOld.2
  have hQKeep := hQ
  obtain ⟨hCanonicalQ,_hAdQ,_hNJ,hN5,_hWidthQ,_hMapQ,_hFlatQ,_hNoQ,hCases⟩ := hQ
  have hChoices : EightSixFiveChoices (wordPrefix (columnSum q N) 5) := by
    rcases hCases with hZero | hOne
    · rcases hZero.2 with h4 | h9
      · exact Or.inl h4
      · exact Or.inr (Or.inl h9)
    · exact Or.inr (Or.inr hOne.2)
  obtain ⟨r,I,hCanonicalR,hRest⟩ :=
    actual_eight_six_five_flat_predecessor (t-3) N q hN5 hCanonicalQ hChoices
  have hCanonicalR' : Canonical (orbit 196 (t-4)) r I := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using hCanonicalR
  exact ⟨hKeep,e,K,hFixed,p,J,hP,q,N,hQKeep,r,I,hCanonicalR',hRest⟩

#print axioms actual_zero_theta_epsilon_one_flat_R_history
end P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFlatRHistory
