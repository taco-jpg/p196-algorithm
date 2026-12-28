import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Four actual nongrowing maps with lower1001/reflected0101 and output two/three/eleven/twelve give four complete correlated older rows. A separate mixed growing nine inlet gives M current fifteen/sixteen when K current five/six; no future M reflected bit is fixed and no guard is assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.SevenFourSevenOlderFollowing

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

theorem four_nongrowing_two_three_eleven_twelve_profiles
    (k j c b f : Nat → Nat) (W i : Nat)
    (hk : Admissible W k) (hj : Admissible W j)
    (hc : Admissible W c) (hb : Admissible W b)
    (hi : i<W)
    (hKNG : carry k W=0) (hJNG : carry j W=0)
    (hCNG : carry c W=0) (hBNG : carry b W=0)
    (hKJ : nextColumns k W i=j i) (hJC : nextColumns j W i=c i)
    (hCB : nextColumns c W i=b i) (hBF : nextColumns b W i=f i)
    (hLower : carry k i=1 ∧ carry j i=0 ∧ carry c i=0 ∧ carry b i=1)
    (hBack : backCarry k W i=0 ∧ backCarry j W i=1 ∧
      backCarry c W i=0 ∧ backCarry b W i=1)
    (hChoices : f i=2 ∨ f i=3 ∨ f i=11 ∨ f i=12) :
    carry k (i+1)=0 ∧ carry j (i+1)=1 ∧
    carry c (i+1)=0 ∧ carry b (i+1)=1 ∧
    ((f i=2 ∧ k i=5 ∧ j i=12 ∧ c i=5 ∧ b i=10 ∧
      backCarry k W (i+1)=1 ∧ backCarry j W (i+1)=1 ∧
      backCarry c W (i+1)=0 ∧ backCarry b W (i+1)=1) ∨
     (f i=3 ∧ k i=5 ∧ j i=12 ∧ c i=5 ∧ b i=11 ∧
      backCarry k W (i+1)=1 ∧ backCarry j W (i+1)=1 ∧
      backCarry c W (i+1)=1 ∧ backCarry b W (i+1)=0) ∨
     (f i=11 ∧ k i=6 ∧ j i=13 ∧ c i=7 ∧ b i=15 ∧
      backCarry k W (i+1)=0 ∧ backCarry j W (i+1)=1 ∧
      backCarry c W (i+1)=1 ∧ backCarry b W (i+1)=0) ∨
     (f i=12 ∧ k i=6 ∧ j i=13 ∧ c i=7 ∧ b i=15 ∧
      backCarry k W (i+1)=0 ∧ backCarry j W (i+1)=1 ∧
      backCarry c W (i+1)=1 ∧ backCarry b W (i+1)=1)) := by
  obtain ⟨hKL,hJL,hCL,hBL⟩ := hLower
  obtain ⟨hKB,hJB,hCBk,hBB⟩ := hBack
  have hKC := column_constraints k W i hk hi
  have hJCst := column_constraints j W i hj hi
  have hCC := column_constraints c W i hc hi
  have hBC := column_constraints b W i hb hi
  have hCNextLow : carry c (i+1)=0 := by omega
  have hBLo : 9≤b i := by omega
  have hBNextLow : carry b (i+1)=1 := by omega
  have eKJ := nongrowing_balance k W i hk hi hKNG
  have eJC := nongrowing_balance j W i hj hi hJNG
  have eCB := nongrowing_balance c W i hc hi hCNG
  have eBF := nongrowing_balance b W i hb hi hBNG
  rw [hKJ,hKL,hKB] at eKJ
  rw [hJC,hJL,hJB] at eJC
  rw [hCB,hCL,hCBk,hCNextLow] at eCB
  rw [hBF,hBL,hBB,hBNextLow] at eBF
  have hFHi : f i≤12 := by
    rcases hChoices with hTwo | hThree | hEleven | hTwelve <;> omega
  have hJNextLow : carry j (i+1)=1 := by
    by_cases hZero : carry j (i+1)=0
    · have hJNine : j i=9 := by omega
      have hCLo : 8≤c i := by omega
      have hBHigh : 16≤b i := by omega
      omega
    · omega
  have hKNextLow : carry k (i+1)=0 := by
    by_cases hZero : carry k (i+1)=0
    · exact hZero
    · have hOne : carry k (i+1)=1 := by omega
      have hKNine : k i=9 := by omega
      have hKNextBack : backCarry k W (i+1)=0 := by omega
      have hJNine : j i=9 := by omega
      omega
  refine ⟨hKNextLow,hJNextLow,hCNextLow,hBNextLow,?_⟩
  rcases hChoices with hTwo | hThree | hEleven | hTwelve
  · exact Or.inl ⟨hTwo,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨hThree,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hEleven,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hTwelve,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩))


theorem growing_nine_mixed_five_six_profile
    (m k : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hRoom : 0<i ∧ i<N)
    (hGrow : carry m N=1) (hMK : nextColumns m N i=k i)
    (hPrevious : m (i-1)=9) (hLower : carry m i=0)
    (hPreviousBack : backCarry m N (i-1)=1)
    (hBack : backCarry m N i=1)
    (hChoices : k i=5 ∨ k i=6) :
    m i=k i+10 ∧ carry m (i+1)=1 ∧
    ((k i=5 ∧ m i=15) ∨ (k i=6 ∧ m i=16)) := by
  have hMC := column_constraints m N i hm hRoom.2
  have hBalance := growing_balance m N i hm hRoom.1 hRoom.2 hGrow
  rw [hMK,hPrevious,hLower,hPreviousBack,hBack] at hBalance
  have hMLo : 9≤m i := by omega
  have hNextLow : carry m (i+1)=1 := by
    rcases hChoices with hFive | hSix <;> omega
  have hExact : m i=k i+10 := by omega
  refine ⟨hExact,hNextLow,?_⟩
  rcases hChoices with hFive | hSix
  · exact Or.inl ⟨hFive,by omega⟩
  · exact Or.inr ⟨hSix,by omega⟩


#print axioms four_nongrowing_two_three_eleven_twelve_profiles
#print axioms growing_nine_mixed_five_six_profile
end P196.Direct196Nongrowth.SevenFourSevenOlderFollowing
