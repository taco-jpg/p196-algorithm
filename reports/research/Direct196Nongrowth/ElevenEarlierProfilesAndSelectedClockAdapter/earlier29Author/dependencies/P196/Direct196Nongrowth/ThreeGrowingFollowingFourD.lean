import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Exact thirteen correlated predecessor profiles for the four allowed D values. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingFollowingFourD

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

theorem three_growing_following_four_D_profiles
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e)
    (hRoom : 0<i ∧ i<N)
    (hGrowth : carry f N=1 ∧ carry a (N+1)=1 ∧ carry e (N+2)=1)
    (hMaps : nextColumns f N i=a i ∧ nextColumns a (N+1) i=e i ∧
      nextColumns e (N+2) i=d i)
    (hDOptions : d i=4 ∨ d i=5 ∨ d i=6 ∨ d i=9)
    (hPreviousBackA : backCarry a (N+1) (i-1)=0)
    (hPrevious :
      ((((f (i-1)=5 ∧ carry f i=0 ∧ backCarry f N (i-1)=0) ∨
         (f (i-1)=14 ∧ carry f i=1 ∧ backCarry f N (i-1)=1)) ∧
        a (i-1)=8 ∧ e (i-1)=11 ∧ carry a i=0 ∧ carry e i=1 ∧
        backCarry e (N+2) (i-1)=1) ∨
       (((f (i-1)=6 ∧ carry f i=0 ∧ backCarry f N (i-1)=0) ∨
         (f (i-1)=15 ∧ carry f i=1 ∧ backCarry f N (i-1)=1)) ∧
        a (i-1)=9 ∧ e (i-1)=2 ∧ carry a i=1 ∧ carry e i=0 ∧
        backCarry e (N+2) (i-1)=0 ∧ backCarry a (N+1) i=0))) :
    carry e (i+1)=1 ∧ backCarry e (N+2) i=1 ∧
    ((f i=0 ∧ a i=5 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=3 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=7 ∧ a i=12 ∧ e i=11 ∧ d i=4 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=8 ∧ a i=13 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=9 ∧ a i=14 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5) ∧ backCarry f N (i+1)=0) ∨
      (f i=12 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=16 ∧ a i=12 ∧ e i=11 ∧ d i=4 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=17 ∧ a i=13 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=18 ∧ a i=14 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=9 ∧ a i=4 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=1 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=14) ∧ backCarry f N (i+1)=0) ∨
      (f i=9 ∧ a i=5 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=14) ∧ backCarry f N (i+1)=1) ∨
      (f i=0 ∧ a i=6 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=6 ∨ f (i-1)=15)) ∨
      (f i=9 ∧ a i=6 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=15) ∧ backCarry f N (i+1)=1)) := by
  have hFC := column_constraints f N i hf hRoom.2
  have hAC := column_constraints a (N+1) i ha (by omega)
  have hEC := column_constraints e (N+2) i he (by omega)
  have hFA := growing_balance f N i hf hRoom.1 hRoom.2 hGrowth.1
  have hAE := growing_balance a (N+1) i ha hRoom.1 (by omega) hGrowth.2.1
  have hED := growing_balance e (N+2) i he hRoom.1 (by omega) hGrowth.2.2
  rw [hMaps.1] at hFA
  rw [hMaps.2.1,hPreviousBackA] at hAE
  rw [hMaps.2.2] at hED
  have hDLower : 4≤d i := by rcases hDOptions with h | h | h | h <;> omega
  have hDUpper : d i≤9 := by rcases hDOptions with h | h | h | h <;> omega
  have hRows : (f i=0 ∧ a i=5 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=3 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=7 ∧ a i=12 ∧ e i=11 ∧ d i=4 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=8 ∧ a i=13 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=9 ∧ a i=14 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5) ∧ backCarry f N (i+1)=0) ∨
      (f i=12 ∧ a i=8 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=16 ∧ a i=12 ∧ e i=11 ∧ d i=4 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=17 ∧ a i=13 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=18 ∧ a i=14 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧ (f (i-1)=5 ∨ f (i-1)=14)) ∨
      (f i=9 ∧ a i=4 ∧ e i=12 ∧ d i=5 ∧ carry f (i+1)=1 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=14) ∧ backCarry f N (i+1)=0) ∨
      (f i=9 ∧ a i=5 ∧ e i=13 ∧ d i=6 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=14) ∧ backCarry f N (i+1)=1) ∨
      (f i=0 ∧ a i=6 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f N i=0 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=6 ∨ f (i-1)=15)) ∨
      (f i=9 ∧ a i=6 ∧ e i=16 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f N i=1 ∧ carry a (i+1)=0 ∧ backCarry a (N+1) i=0 ∧ (f (i-1)=15) ∧ backCarry f N (i+1)=1) := by
    rcases hPrevious with hFirst | hSecond
    · rcases hFirst with ⟨hFPhase,hAPrev,hEPrev,hALow,hELow,hEBackPrev⟩
      rw [hAPrev,hALow] at hAE
      rw [hEPrev,hELow,hEBackPrev] at hED
      have hELowNext : carry e (i+1)=1 := by omega
      have hEBack : backCarry e (N+2) i=1 := by omega
      have hERel : e i=d i+7 := by omega
      have hANextBack : carry a (i+1)=backCarry a (N+1) i := by omega
      have hARel : a i+1=d i+9*backCarry a (N+1) i := by omega
      rcases hFPhase with hPhaseFirst | hPhaseSecond
      · rcases hPhaseFirst with ⟨hFPrev,hFLow,hFBackPrev⟩
        have hFRel : a i+10*carry f (i+1)=f i+5+backCarry f N i := by omega
        have hFValues : f i=0 ∨ f i=1 ∨ f i=2 ∨ f i=3 ∨ f i=4 ∨ f i=5 ∨ f i=6 ∨ f i=7 ∨ f i=8 ∨ f i=9 ∨ f i=10 ∨ f i=11 ∨ f i=12 ∨ f i=13 ∨ f i=14 ∨ f i=15 ∨ f i=16 ∨ f i=17 ∨ f i=18 := by omega
        rcases hFValues with hF0 | hF1 | hF2 | hF3 | hF4 | hF5 | hF6 | hF7 | hF8 | hF9 | hF10 | hF11 | hF12 | hF13 | hF14 | hF15 | hF16 | hF17 | hF18
        · exact Or.inl (by omega)
        · exfalso; omega
        · exfalso; omega
        · exact Or.inr (Or.inl (by omega))
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · exfalso; omega
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
      · rcases hPhaseSecond with ⟨hFPrev,hFLow,hFBackPrev⟩
        have hFRel : a i+10*carry f (i+1)=f i+5+backCarry f N i := by omega
        have hFValues : f i=0 ∨ f i=1 ∨ f i=2 ∨ f i=3 ∨ f i=4 ∨ f i=5 ∨ f i=6 ∨ f i=7 ∨ f i=8 ∨ f i=9 ∨ f i=10 ∨ f i=11 ∨ f i=12 ∨ f i=13 ∨ f i=14 ∨ f i=15 ∨ f i=16 ∨ f i=17 ∨ f i=18 := by omega
        rcases hFValues with hF0 | hF1 | hF2 | hF3 | hF4 | hF5 | hF6 | hF7 | hF8 | hF9 | hF10 | hF11 | hF12 | hF13 | hF14 | hF15 | hF16 | hF17 | hF18
        · exact Or.inl (by omega)
        · exfalso; omega
        · exfalso; omega
        · exact Or.inr (Or.inl (by omega))
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
        · have hFNextBack : backCarry f N (i+1)=0 ∨ backCarry f N (i+1)=1 := by omega
          rcases hFNextBack with hFNextBack | hFNextBack
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
        · exfalso; omega
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    · rcases hSecond with ⟨hFPhase,hAPrev,hEPrev,hALow,hELow,hEBackPrev,hABack⟩
      rw [hAPrev,hALow,hABack] at hAE
      rw [hEPrev,hELow,hEBackPrev] at hED
      have hALowNext : carry a (i+1)=0 := by omega
      have hELowNext : carry e (i+1)=1 := by omega
      have hEBack : backCarry e (N+2) i=1 := by omega
      have hERel : e i=d i+7 := by omega
      have hARel : a i+3=d i := by omega
      have hFRel : a i+10*carry f (i+1)=f i+6+backCarry f N i := by
        rcases hFPhase with hPhase | hPhase <;> omega
      have hDNine : d i=9 := by
        rcases hDOptions with h | h | h | h <;> omega
      have hASix : a i=6 := by omega
      rcases hFPhase with hPhaseFirst | hPhaseSecond
      · rcases hPhaseFirst with ⟨hFPrev,hFLow,hFBackPrev⟩
        have hFValues : f i=0 ∨ f i=1 ∨ f i=2 ∨ f i=3 ∨ f i=4 ∨ f i=5 ∨ f i=6 ∨ f i=7 ∨ f i=8 ∨ f i=9 ∨ f i=10 ∨ f i=11 ∨ f i=12 ∨ f i=13 ∨ f i=14 ∨ f i=15 ∨ f i=16 ∨ f i=17 ∨ f i=18 := by omega
        rcases hFValues with hF0 | hF1 | hF2 | hF3 | hF4 | hF5 | hF6 | hF7 | hF8 | hF9 | hF10 | hF11 | hF12 | hF13 | hF14 | hF15 | hF16 | hF17 | hF18
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
      · rcases hPhaseSecond with ⟨hFPrev,hFLow,hFBackPrev⟩
        have hFValues : f i=0 ∨ f i=1 ∨ f i=2 ∨ f i=3 ∨ f i=4 ∨ f i=5 ∨ f i=6 ∨ f i=7 ∨ f i=8 ∨ f i=9 ∨ f i=10 ∨ f i=11 ∨ f i=12 ∨ f i=13 ∨ f i=14 ∨ f i=15 ∨ f i=16 ∨ f i=17 ∨ f i=18 := by omega
        rcases hFValues with hF0 | hF1 | hF2 | hF3 | hF4 | hF5 | hF6 | hF7 | hF8 | hF9 | hF10 | hF11 | hF12 | hF13 | hF14 | hF15 | hF16 | hF17 | hF18
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))))))
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
  have hELower : 11≤e i := by
    rcases hRows with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 <;> omega
  have hELowNext : carry e (i+1)=1 := by omega
  have hEBack : backCarry e (N+2) i=1 := by omega
  exact ⟨hELowNext,hEBack,hRows⟩

#print axioms P196.Direct196Nongrowth.ThreeGrowingFollowingFourD.three_growing_following_four_D_profiles
end P196.Direct196Nongrowth.ThreeGrowingFollowingFourD
