import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Exact incompatible SAME-row bounds for the F12three/F13six-or-fifteen continuation. New full29 gives Dnext2/3; full19 gives Dnext>=9. Actual consumer pending. No additional S14 guard is used.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenOneThreeLast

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

theorem after_fifteen_nine_small_d
    (d u r q s v : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hq : Admissible N q) (hs : Admissible (N+1) s) (hv : Admissible (N+1) v)
    (hi : 0<i) (hRoom : i+1<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0) (hRNG : carry r N=0)
    (hQG : carry q N=1) (hSNG : carry s (N+1)=0)
    (hDU : ∀ j, j<N → nextColumns d N j=u j)
    (hUR : ∀ j, j<N → nextColumns u N j=r j)
    (hRQ : ∀ j, j<N → nextColumns r N j=q j)
    (hQS : ∀ j, j<N → nextColumns q N j=s j)
    (hSV : ∀ j, j<N+1 → nextColumns s (N+1) j=v j)
    (hQPrev : q (i-1)=15)
    (hLow : carry d i=0 ∧ carry u i=1 ∧ carry r i=1 ∧
      carry q i=1 ∧ carry s i=1 ∧ carry v i=1)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=0 ∧ backCarry r N i=1 ∧
      backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0) :
    s i=9 ∧ v i=9 ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=0 ∧ carry r (i+1)=1 ∧
    carry s (i+1)=1 ∧ carry v (i+1)=1 ∧
    ((d i=2 ∧ u i=5 ∧ r i=11 ∧ q i=3 ∧
      backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧
      backCarry q N i=0 ∧ carry q (i+1)=0) ∨
     (d i=3 ∧ u i=7 ∧ r i=15 ∧ q i=12 ∧
      backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧
      backCarry q N i=1 ∧ carry q (i+1)=1)) := by
  have hPred : i-1+1=i := by omega
  have hDI := column_constraints d N i hd (by omega)
  have hUI := column_constraints u N i hu (by omega)
  have hRI := column_constraints r N i hr (by omega)
  have hQI := column_constraints q N i hq (by omega)
  have hSI := column_constraints s (N+1) i hs (by omega)
  have hVI := column_constraints v (N+1) i hv (by omega)
  have hQPreviousBounds := column_constraints q N (i-1) hq (by omega)
  rw [hPred] at hQPreviousBounds
  have hDMap := nongrowing_balance d N i hd (by omega) hDNG
  rw [hDU i (by omega)] at hDMap
  have hUMap := nongrowing_balance u N i hu (by omega) hUNG
  rw [hUR i (by omega)] at hUMap
  have hRMap := nongrowing_balance r N i hr (by omega) hRNG
  rw [hRQ i (by omega)] at hRMap
  have hQMap := growing_balance q N i hq hi (by omega) hQG
  rw [hQS i (by omega)] at hQMap
  have hSMap := nongrowing_balance s (N+1) i hs (by omega) hSNG
  rw [hSV i (by omega)] at hSMap
  have hSLocal : s i≤4 ∨ s i=9 := by omega
  have hQPreviousBack : backCarry q N (i-1)=1 := by omega
  have hSLower : 5≤s i := by omega
  have hSExact : s i=9 := by omega
  have hSAfterBack : backCarry s (N+1) (i+1)=0 := by omega
  have hVExact : v i=9 := by omega
  have hVAfterBack : backCarry v (N+1) (i+1)=0 := by omega
  have hQCases : q i=3 ∨ q i=12 := by omega
  rcases hQCases with hThree | hTwelve <;> omega


theorem three_growing_six_fifteen_lower
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent :
      (f i=6 ∧ backCarry f L i=0 ∧ carry f (i+1)=0) ∨
      (f i=15 ∧ backCarry f L i=1 ∧ carry f (i+1)=1))
    (hAEPrevious : a i=9 ∧ e i=13 ∧
      backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1)
    (hNextLow : carry a (i+1)=0 ∧ carry e (i+1)=1) :
    9≤d (i+1) ∧ a (i+1)+4=d (i+1) ∧
    5≤a (i+1) ∧ a (i+1)≤9 ∧ e (i+1)=a (i+1)+9 ∧
    backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧
    carry a (i+2)=0 ∧ carry e (i+2)=1 := by
  have hPred : (i+1)-1=i := by omega
  have hFI := column_constraints f L i hf (by omega)
  have hFNext := column_constraints f L (i+1) hf (by omega)
  change f (i+1)≤18 ∧ carry f (i+1)≤1 ∧ carry f (i+2)≤1 ∧
    backCarry f L (i+1)≤1 ∧ backCarry f L (i+2)≤1 ∧
    10*carry f (i+2)≤f (i+1)+carry f (i+1) ∧
    f (i+1)+carry f (i+1)≤10*carry f (i+2)+9 ∧
    10*backCarry f L (i+1)≤f (i+1)+backCarry f L (i+2) ∧
    f (i+1)+backCarry f L (i+2)≤10*backCarry f L (i+1)+9 at hFNext
  have hAI := column_constraints a (L+1) i ha (by omega)
  have hANext := column_constraints a (L+1) (i+1) ha (by omega)
  change a (i+1)≤18 ∧ carry a (i+1)≤1 ∧ carry a (i+2)≤1 ∧
    backCarry a (L+1) (i+1)≤1 ∧ backCarry a (L+1) (i+2)≤1 ∧
    10*carry a (i+2)≤a (i+1)+carry a (i+1) ∧
    a (i+1)+carry a (i+1)≤10*carry a (i+2)+9 ∧
    10*backCarry a (L+1) (i+1)≤a (i+1)+backCarry a (L+1) (i+2) ∧
    a (i+1)+backCarry a (L+1) (i+2)≤10*backCarry a (L+1) (i+1)+9 at hANext
  have hEI := column_constraints e (L+2) i he (by omega)
  have hENext := column_constraints e (L+2) (i+1) he (by omega)
  change e (i+1)≤18 ∧ carry e (i+1)≤1 ∧ carry e (i+2)≤1 ∧
    backCarry e (L+2) (i+1)≤1 ∧ backCarry e (L+2) (i+2)≤1 ∧
    10*carry e (i+2)≤e (i+1)+carry e (i+1) ∧
    e (i+1)+carry e (i+1)≤10*carry e (i+2)+9 ∧
    10*backCarry e (L+2) (i+1)≤e (i+1)+backCarry e (L+2) (i+2) ∧
    e (i+1)+backCarry e (L+2) (i+2)≤10*backCarry e (L+2) (i+1)+9 at hENext
  have hFMap := growing_balance f L (i+1) hf (by omega) (by omega) hFG
  rw [hFA,hPred] at hFMap
  change a (i+1)+10*(carry f (i+2)+backCarry f L i)=
    f (i+1)+f i+carry f (i+1)+backCarry f L (i+1) at hFMap
  have hAMap := growing_balance a (L+1) (i+1) ha (by omega) (by omega) hAG
  rw [hAE,hPred] at hAMap
  change e (i+1)+10*(carry a (i+2)+backCarry a (L+1) i)=
    a (i+1)+a i+carry a (i+1)+backCarry a (L+1) (i+1) at hAMap
  have hEMap := growing_balance e (L+2) (i+1) he (by omega) (by omega) hEG
  rw [hED,hPred] at hEMap
  change d (i+1)+10*(carry e (i+2)+backCarry e (L+2) i)=
    e (i+1)+e i+carry e (i+1)+backCarry e (L+2) (i+1) at hEMap
  have hABackNext : backCarry a (L+1) (i+1)=0 := by omega
  have hAUpper : a (i+1)≤9 := by omega
  have hALower : 5≤a (i+1) := by
    rcases hCurrent with hSix | hFifteen <;> omega
  have hALowNext : carry a (i+2)=0 := by omega
  have hEExact : e (i+1)=a (i+1)+9 := by omega
  have hEBackNext : backCarry e (L+2) (i+1)=1 := by omega
  have hELowNext : carry e (i+2)=1 := by omega
  omega


#print axioms after_fifteen_nine_small_d
#print axioms three_growing_six_fifteen_lower
end P196.Direct196Nongrowth.HighSeventeenOneThreeLast
