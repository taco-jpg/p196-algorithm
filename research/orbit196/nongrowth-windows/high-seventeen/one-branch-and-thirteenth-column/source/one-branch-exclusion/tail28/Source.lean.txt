import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Exact SAME older F11one/F12 correlation. Both previous M phases and all actual reflected carries remain explicit. No global orbit exclusion is asserted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)


private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he


private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he


private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

theorem high_seventeen_one_twelfth_matched
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c) (hb : Admissible (N+1) b)
    (hi : 0<i) (hRoom : i<N)
    (hMG : carry m N=1) (hKNG : carry k (N+1)=0)
    (hJNG : carry j (N+1)=0) (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : nextColumns m N i=k i) (hKJ : nextColumns k (N+1) i=j i)
    (hJC : nextColumns j (N+1) i=c i) (hCB : nextColumns c (N+1) i=b i)
    (hBF : nextColumns b (N+1) i=f i)
    (hMPrev : m (i-1)=8 ∨ m (i-1)=17)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0)
    (hF : f i=3 ∨ f i=4 ∨ f i=12 ∨ f i=13) :
    k i=12 ∧ (m i=4 ∨ m i=13) ∧
    m i=4+9*backCarry m N i ∧ carry m (i+1)=backCarry m N i ∧
    carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    backCarry j (N+1) (i+1)=1 ∧
    ((f i=3 ∧ j i=4 ∧ c i=10 ∧ b i=1 ∧
      backCarry k (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=0 ∧
      backCarry b (N+1) (i+1)=1) ∨
     (f i=4 ∧ j i=4 ∧ c i=10 ∧ b i=2 ∧
      backCarry k (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧
      backCarry b (N+1) (i+1)=0) ∨
     (f i=12 ∧ j i=5 ∧ c i=12 ∧ b i=6 ∧
      backCarry k (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1 ∧
      backCarry b (N+1) (i+1)=0) ∨
     (f i=13 ∧ j i=5 ∧ c i=12 ∧ b i=6 ∧
      backCarry k (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1 ∧
      backCarry b (N+1) (i+1)=1)) := by
  have hPred : i-1+1=i := by omega
  have hM := column_constraints m N i hm (by omega)
  have hMPrevious := column_constraints m N (i-1) hm (by omega)
  rw [hPred] at hMPrevious
  have hK := column_constraints k (N+1) i hk (by omega)
  have hJ := column_constraints j (N+1) i hj (by omega)
  have hC := column_constraints c (N+1) i hc (by omega)
  have hB := column_constraints b (N+1) i hb (by omega)
  have hMMap := growing_balance m N i hm hi hRoom hMG
  rw [hMK] at hMMap
  have hKMap := nongrowing_balance k (N+1) i hk (by omega) hKNG
  rw [hKJ] at hKMap
  have hJMap := nongrowing_balance j (N+1) i hj (by omega) hJNG
  rw [hJC] at hJMap
  have hCMap := nongrowing_balance c (N+1) i hc (by omega) hCNG
  rw [hCB] at hCMap
  have hBMap := nongrowing_balance b (N+1) i hb (by omega) hBNG
  rw [hBF] at hBMap
  have hKExact : k i=12 := by omega
  have hMExact : m i=4 ∨ m i=13 := by
    rcases hMPrev with hEight | hSeventeen <;> omega
  rcases hF with hThree | hFour | hTwelve | hThirteen <;> omega


#print axioms high_seventeen_one_twelfth_matched
theorem high_seventeen_one_high_twelfth_tail
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c) (hb : Admissible (N+1) b)
    (hi : 0<i) (hRoom : i<N)
    (hMG : carry m N=1) (hKNG : carry k (N+1)=0)
    (hJNG : carry j (N+1)=0) (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : nextColumns m N i=k i) (hKJ : nextColumns k (N+1) i=j i)
    (hJC : nextColumns j (N+1) i=c i) (hCB : nextColumns c (N+1) i=b i)
    (hBF : nextColumns b (N+1) i=f i)
    (hMPrev : m (i-1)=4 ∨ m (i-1)=13)
    (hLow : carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=1 ∧
      backCarry c (N+1) i=1) :
    m (i-1)=4 ∧ m i=9 ∧ k i=14 ∧ j i=9 ∧ c i=9 ∧ b i=0 ∧
    (f i=0 ∨ f i=1) ∧
    carry m i=0 ∧ backCarry m N i=1 ∧
    carry m (i+1)=0 ∧ backCarry m N (i+1)=1 ∧
    backCarry b (N+1) i=0 ∧
    carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=1 ∧
    backCarry c (N+1) (i+1)=1 := by
  have hPred : i-1+1=i := by omega
  have hM := column_constraints m N i hm (by omega)
  have hMPrevious := column_constraints m N (i-1) hm (by omega)
  rw [hPred] at hMPrevious
  have hK := column_constraints k (N+1) i hk (by omega)
  have hJ := column_constraints j (N+1) i hj (by omega)
  have hC := column_constraints c (N+1) i hc (by omega)
  have hB := column_constraints b (N+1) i hb (by omega)
  have hMMap := growing_balance m N i hm hi hRoom hMG
  rw [hMK] at hMMap
  have hKMap := nongrowing_balance k (N+1) i hk (by omega) hKNG
  rw [hKJ] at hKMap
  have hJMap := nongrowing_balance j (N+1) i hj (by omega) hJNG
  rw [hJC] at hJMap
  have hCMap := nongrowing_balance c (N+1) i hc (by omega) hCNG
  rw [hCB] at hCMap
  have hBMap := nongrowing_balance b (N+1) i hb (by omega) hBNG
  rw [hBF] at hBMap
  have hKUpper : k i≤14 := by
    rcases hMPrev with hFour | hThirteen <;> omega
  have hKExact : k i=14 := by omega
  have hJExact : j i=9 := by omega
  have hCExact : c i=9 := by omega
  have hBExact : b i=0 := by omega
  rcases hMPrev with hFour | hThirteen <;> omega

#print axioms high_seventeen_one_high_twelfth_tail

end P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched
