import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. New universal point bound for the surviving high17 one-four F13five/F14three obstruction. Existing primitive helper bodies reused literally from native-passed f4dc. No enumeration certificate or orbit witness is assumed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeNongrowingHighZeroZeroBound

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)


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


private theorem narrow_low_zero (x n : Nat)
    (_hUpper : x≤9) (_hLower : 10*n≤x) : n=0 := by
  omega

private theorem narrow_middle_four (j c b : Nat)
    (_hC : c≤9) (_hMap : c=2*j+b) : j≤4 := by
  omega

private theorem narrow_high_ten (k j n b : Nat)
    (_hK : k≤10) (_hJ : j≤4) (_hB : b≤1)
    (_hLow : 10*n≤k) (_hHigh : k≤10*n+9)
    (_hBack : 10≤k+b) (_hMap : j+10*(n+1)=2*k+b) :
    k=10 ∧ n=1 ∧ j≤1 := by
  omega

private theorem narrow_middle_three (j c b : Nat)
    (_hJ : j≤1) (_hB : b≤1) (_hMap : c=2*j+b) : c≤3 := by
  omega

private theorem narrow_last_eight (c b n cb : Nat)
    (_hC : c≤3) (_hCB : cb≤1) (_hLow : 10*n≤c+1)
    (_hMap : b+10*n=2*c+1+cb) : b≤8 := by
  omega

theorem three_nongrowing_high_zero_zero_bound
    (k j c b : Nat → Nat) (L i : Nat)
    (hk : Admissible L k) (hj : Admissible L j) (hc : Admissible L c)
    (hi : i<L)
    (hKNG : carry k L=0) (hJNG : carry j L=0) (hCNG : carry c L=0)
    (hKJ : nextColumns k L i=j i)
    (hJC : nextColumns j L i=c i)
    (hCB : nextColumns c L i=b i)
    (hKBound : k i≤10)
    (hLow : carry k i=0 ∧ carry j i=0 ∧ carry c i=1)
    (hBack : backCarry k L i=1 ∧ backCarry j L i=0 ∧ backCarry c L i=0) :
    k i=10 ∧ j i≤1 ∧ c i≤3 ∧ b i≤8 := by
  have hKI := column_constraints k L i hk hi
  have hJI := column_constraints j L i hj hi
  have hCI := column_constraints c L i hc hi
  have hKMap := nongrowing_balance k L i hk hi hKNG
  rw [hKJ] at hKMap
  have hJMap := nongrowing_balance j L i hj hi hJNG
  rw [hJC] at hJMap
  have hCMap := nongrowing_balance c L i hc hi hCNG
  rw [hCB] at hCMap
  rcases hLow with ⟨hLK,hLJ,hLC⟩
  rcases hBack with ⟨hBK,hBJ,hBC⟩
  have hJUpper : j i≤9 := by omega
  have hCUpper : c i≤9 := by omega
  have hJLowNext := narrow_low_zero (j i) (carry j (i+1)) hJUpper
    (by simpa only [hLJ,Nat.add_zero] using hJI.2.2.2.2.2.1)
  have hJMapSmall : c i=2*j i+backCarry j L (i+1) := by
    simpa only [hLJ,hBJ,hJLowNext,Nat.add_zero,Nat.mul_zero,Nat.zero_add] using hJMap
  have hJFour := narrow_middle_four (j i) (c i) (backCarry j L (i+1))
    hCUpper hJMapSmall
  have hKMapSmall : j i+10*(carry k (i+1)+1)=2*k i+backCarry k L (i+1) := by
    simpa only [hBK,hLK,Nat.add_zero] using hKMap
  have hKTen := narrow_high_ten (k i) (j i) (carry k (i+1))
    (backCarry k L (i+1)) hKBound hJFour hKI.2.2.2.2.1
    (by simpa only [hLK,Nat.add_zero] using hKI.2.2.2.2.2.1)
    (by simpa only [hLK,Nat.add_zero] using hKI.2.2.2.2.2.2.1)
    (by simpa only [hBK,Nat.mul_one] using hKI.2.2.2.2.2.2.2.1)
    hKMapSmall
  have hCThree := narrow_middle_three (j i) (c i) (backCarry j L (i+1))
    hKTen.2.2 hJI.2.2.2.2.1 hJMapSmall
  have hCMapSmall : b i+10*carry c (i+1)=2*c i+1+backCarry c L (i+1) := by
    simpa only [hBC,hLC,Nat.add_zero] using hCMap
  have hBEight := narrow_last_eight (c i) (b i) (carry c (i+1))
    (backCarry c L (i+1)) hCThree hCI.2.2.2.2.1
    (by simpa only [hLC] using hCI.2.2.2.2.2.1)
    hCMapSmall
  exact ⟨hKTen.1,hKTen.2.2,hCThree,hBEight⟩

#print axioms three_nongrowing_high_zero_zero_bound
end P196.Direct196Nongrowth.ThreeNongrowingHighZeroZeroBound
