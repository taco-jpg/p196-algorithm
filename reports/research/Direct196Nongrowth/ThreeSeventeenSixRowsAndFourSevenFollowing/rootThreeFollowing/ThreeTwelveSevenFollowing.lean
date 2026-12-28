import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Correlated continuation of the D3/D20seventeen branch. Three growing predecessors3/12/7 and a zero reflected D carry; no following guard or original196 occurrence assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeTwelveSevenFollowing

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

theorem three_growing_three_twelve_seven_small_profiles
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hFPrev : f (i-1)=3) (hAPrev : a (i-1)=12)
    (hEPrev : e (i-1)=7)
    (hDBack : backCarry d (N+3) i=0) :
    carry f i=0 ∧ carry a i=1 ∧ carry e i=0 ∧
    backCarry a (N+1) i=0 ∧ 8≤d i ∧ d i≤9 ∧
    ((a i=7 ∧ e i=10 ∧ d i=8 ∧
        carry a (i+1)=0 ∧ carry e (i+1)=1 ∧
        backCarry e (N+2) i=1 ∧
        ((f i=4 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
         (f i=13 ∧ carry f (i+1)=1 ∧ backCarry f N i=1))) ∨
     (a i=8 ∧ e i=11 ∧ d i=9 ∧
        carry a (i+1)=0 ∧ carry e (i+1)=1 ∧
        backCarry e (N+2) i=1 ∧ backCarry d (N+3) (i+1)=0 ∧
        ((f i=5 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
         (f i=14 ∧ carry f (i+1)=1 ∧ backCarry f N i=1))) ∨
     (a i=9 ∧ e i=2 ∧ d i=9 ∧
        carry a (i+1)=1 ∧ carry e (i+1)=0 ∧
        backCarry e (N+2) i=0 ∧
        backCarry a (N+1) (i+1)=0 ∧ backCarry d (N+3) (i+1)=0 ∧
        ((f i=6 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
         (f i=15 ∧ carry f (i+1)=1 ∧ backCarry f N i=1)))) := by
  have hPIndex : i-1+1=i := by omega
  have hFP := column_constraints f N (i-1) hf (by omega)
  have hAP := column_constraints a (N+1) (i-1) ha (by omega)
  have hEP := column_constraints e (N+2) (i-1) he (by omega)
  rw [hPIndex] at hFP hAP hEP
  have hFC := column_constraints f N i hf hi
  have hAC := column_constraints a (N+1) i ha (by omega)
  have hEC := column_constraints e (N+2) i he (by omega)
  have hDC := column_constraints d (N+3) i hd (by omega)
  have eF := growing_balance f N i hf hi0 hi hFG
  have eA := growing_balance a (N+1) i ha hi0 (by omega) hAG
  have eE := growing_balance e (N+2) i he hi0 (by omega) hEG
  rw [hFA] at eF
  rw [hAE] at eA
  rw [hED] at eE
  have hFLow : carry f i=0 := by omega
  have hALow : carry a i=1 := by omega
  have hELow : carry e i=0 := by omega
  have hFPrevBack : backCarry f N (i-1)=0 := by omega
  have hAPrevBack : backCarry a (N+1) (i-1)=1 := by omega
  have hEPrevBack : backCarry e (N+2) (i-1)=0 := by omega
  have hDSmall : d i≤9 := by omega
  have hAUpper : a i≤13 := by omega
  have hAChoices : a i=7 ∨ a i=8 ∨ a i=9 := by omega
  have hABack : backCarry a (N+1) i=0 := by omega
  have hDLower : 8≤d i := by omega
  refine ⟨hFLow,hALow,hELow,hABack,hDLower,hDSmall,?_⟩
  rcases hAChoices with hSeven | hEight | hNine
  · left
    have hETen : e i=10 := by omega
    have hDEight : d i=8 := by omega
    have hANextLow : carry a (i+1)=0 := by omega
    have hENextLow : carry e (i+1)=1 := by omega
    have hEBack : backCarry e (N+2) i=1 := by omega
    have hFChoices : f i=4 ∨ f i=13 := by omega
    refine ⟨hSeven,hETen,hDEight,hANextLow,hENextLow,hEBack,?_⟩
    rcases hFChoices with hFour | hThirteen
    · exact Or.inl ⟨hFour,(by omega),(by omega)⟩
    · exact Or.inr ⟨hThirteen,(by omega),(by omega)⟩
  · right; left
    have hEEleven : e i=11 := by omega
    have hDNine : d i=9 := by omega
    have hANextLow : carry a (i+1)=0 := by omega
    have hENextLow : carry e (i+1)=1 := by omega
    have hEBack : backCarry e (N+2) i=1 := by omega
    have hDNextBack : backCarry d (N+3) (i+1)=0 := by omega
    have hFChoices : f i=5 ∨ f i=14 := by omega
    refine ⟨hEight,hEEleven,hDNine,hANextLow,hENextLow,hEBack,hDNextBack,?_⟩
    rcases hFChoices with hFive | hFourteen
    · exact Or.inl ⟨hFive,(by omega),(by omega)⟩
    · exact Or.inr ⟨hFourteen,(by omega),(by omega)⟩
  · right; right
    have hETwo : e i=2 := by omega
    have hDNine : d i=9 := by omega
    have hANextLow : carry a (i+1)=1 := by omega
    have hENextLow : carry e (i+1)=0 := by omega
    have hEBack : backCarry e (N+2) i=0 := by omega
    have hANextBack : backCarry a (N+1) (i+1)=0 := by omega
    have hDNextBack : backCarry d (N+3) (i+1)=0 := by omega
    have hFChoices : f i=6 ∨ f i=15 := by omega
    refine ⟨hNine,hETwo,hDNine,hANextLow,hENextLow,hEBack,hANextBack,hDNextBack,?_⟩
    rcases hFChoices with hSix | hFifteen
    · exact Or.inl ⟨hSix,(by omega),(by omega)⟩
    · exact Or.inr ⟨hFifteen,(by omega),(by omega)⟩

#print axioms P196.Direct196Nongrowth.ThreeTwelveSevenFollowing.three_growing_three_twelve_seven_small_profiles
end P196.Direct196Nongrowth.ThreeTwelveSevenFollowing
