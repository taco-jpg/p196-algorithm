import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. This Foundation-only symbolic supplier joins the SAME future rows with the actual preceding guard arithmetic and current residue exclusions. No new word, orbit or P196 realization is claimed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts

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


theorem high_seventeen_third_future_ports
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
    (hPrev : q (i-1)=17 ∧ s (i-1)=16)
    (hDi : d i=1)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1 ∧
      carry s i=1 ∧ carry s (i-1)=1 ∧ carry v (i-1)=1)
    (hBack : backCarry u N i=0 ∧ backCarry r N i=0)
    (hGuardPrev : 2*(carry s (i-1)+backCarry s (N+1) i)+
      (carry v (i-1)+backCarry v (N+1) i)≤5)
    (hResidue : s i%5≠2 ∧ s i%5≠3) :
    u i=3 ∧ r i=7 ∧ q i=15 ∧ s i=14 ∧ v i=9 ∧
    backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0 ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    backCarry s (N+1) i=1 ∧ backCarry v (N+1) i=0 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=1 ∧ carry v (i+1)=1 := by
  have hPred : i-1+1=i := by omega
  have hDI := column_constraints d N i hd (by omega)
  have hUI := column_constraints u N i hu (by omega)
  have hRI := column_constraints r N i hr (by omega)
  have hQI := column_constraints q N i hq (by omega)
  have hSI := column_constraints s (N+1) i hs (by omega)
  have hVI := column_constraints v (N+1) i hv (by omega)
  have hQPrev := column_constraints q N (i-1) hq (by omega)
  rw [hPred] at hQPrev
  have hSPrev := column_constraints s (N+1) (i-1) hs (by omega)
  rw [hPred] at hSPrev
  have hVPrev := column_constraints v (N+1) (i-1) hv (by omega)
  rw [hPred] at hVPrev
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
  have hSPrevMap := nongrowing_balance s (N+1) (i-1) hs (by omega) hSNG
  rw [hSV (i-1) (by omega),hPred] at hSPrevMap
  have hDLowAfter : carry d (i+1)=0 := by omega
  have hDBack : backCarry d N i=0 := by omega
  have hUCases : u i=3 ∨ u i=4 := by omega
  have hULowAfter : carry u (i+1)=0 := by omega
  have hRCases : 6≤r i ∧ r i≤9 := by omega
  have hQCases : q i=9 ∨ (13≤q i ∧ q i≤18) := by omega
  have hQBackPrev : backCarry q N (i-1)=1 := by omega
  have hQOut : carry q (i+1)=1 := by omega
  have hSCases : s i=7 ∨ s i=8 ∨ (12≤s i ∧ s i≤17) := by omega
  have hSBackPrev : backCarry s (N+1) (i-1)=1 := by omega
  have hVPrevValue : v (i-1)=13+backCarry s (N+1) i := by omega
  have hVLow : carry v i=1 := by omega
  have hSUpper : s i≤14 := by omega
  have hSExact : s i=14 := by omega
  have hSBack : backCarry s (N+1) i=1 := by omega
  have hVBack : backCarry v (N+1) i=0 := by omega
  have hSAfterBack : backCarry s (N+1) (i+1)=0 := by omega
  have hVExact : v i=9 := by omega
  have hQExact : q i=15 := by omega
  have hRExact : r i=7 := by omega
  have hUExact : u i=3 := by omega
  omega


#print axioms high_seventeen_third_future_ports
theorem two_nongrowing_zero_high_zero_bounds
    (d u r : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hi : i<N) (hDNG : carry d N=0) (hUNG : carry u N=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hLow : carry d i=0 ∧ carry u i=0)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0) :
    4≤d i ∧ d i≤7 ∧ 9≤u i ∧ u i≤14 ∧
    (d i=4 → u i=9 ∧ r i=9 ∧
      backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∧
    (d i=7 → u i=14 ∧ backCarry d N (i+1)=0) := by
  have hDI := column_constraints d N i hd hi
  have hUI := column_constraints u N i hu hi
  have hRI := column_constraints r N i hr hi
  have hDMap := nongrowing_balance d N i hd hi hDNG
  rw [hDU] at hDMap
  have hUMap := nongrowing_balance u N i hu hi hUNG
  rw [hUR] at hUMap
  have hDSmall : d i≤9 := by omega
  have hDLowAfter : carry d (i+1)=0 := by omega
  have hUHigh : 9≤u i := by omega
  have hRSmall : r i≤9 := by omega
  have hUBound : u i≤14 := by omega
  have hDBounds : 4≤d i ∧ d i≤7 := by omega
  omega

#print axioms two_nongrowing_zero_high_zero_bounds

theorem three_growing_one_nine_next_corridor
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent :
      (f i=1 ∧ a i=10 ∧ e i=0 ∧ backCarry f L i=0 ∧ backCarry a (L+1) i=1) ∨
      (f i=9 ∧ a i=9 ∧ e i=0 ∧ backCarry f L i=1 ∧ backCarry a (L+1) i=0))
    (hNextLow : carry f (i+1)=0 ∧ carry a (i+1)=1 ∧ carry e (i+1)=0)
    (hDBounds : 4≤d (i+1) ∧ d (i+1)≤7) :
    3≤a (i+1) ∧ a (i+1)≤6 ∧ a (i+1)+1=d (i+1) ∧
    backCarry a (L+1) (i+1)=0 ∧ carry a (i+2)=0 ∧
    carry f (i+2)=backCarry f L (i+1) ∧
    (f i=1 →
      ((2≤f (i+1) ∧ f (i+1)≤5) ∨ (11≤f (i+1) ∧ f (i+1)≤14)) ∧
      f (i+1)+2=d (i+1)+9*backCarry f L (i+1) ∧
      e (i+1)=d (i+1) ∧ backCarry e (L+2) (i+1)=0 ∧ carry e (i+2)=0) ∧
    (f i=9 →
      13≤f (i+1) ∧ f (i+1)≤16 ∧ f (i+1)=d (i+1)+9 ∧
      e (i+1)=d (i+1)+9 ∧ backCarry f L (i+1)=1 ∧
      backCarry e (L+2) (i+1)=1 ∧ carry e (i+2)=1) := by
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
  have hEZero : e i=0 := by omega
  have hEBack : backCarry e (L+2) i=0 := by omega
  have hABounds : 3≤a (i+1) ∧ a (i+1)≤6 := by
    rcases hCurrent with hOne | hNine <;> omega
  have hAAfterLow : carry a (i+2)=0 := by omega
  have hABack : backCarry a (L+1) (i+1)=0 := by omega
  have hAD : a (i+1)+1=d (i+1) := by
    rcases hCurrent with hOne | hNine <;> omega
  rcases hCurrent with hOne | hNine <;> omega

#print axioms three_growing_one_nine_next_corridor

theorem third_future_nine_return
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
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=0 ∧
      carry q i=1 ∧ carry s i=1 ∧ carry v i=1)
    (hBack : backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0 ∧
      backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0) :
    s i=9 ∧ v i=9 ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=0 ∧
    carry s (i+1)=1 ∧ carry v (i+1)=1 ∧
    ((d i=5 ∧ u i=10 ∧ r i=1 ∧ q i=3 ∧
      backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1 ∧
      backCarry q N i=0 ∧ carry q (i+1)=0) ∨
     (d i=6 ∧ u i=13 ∧ r i=6 ∧ q i=12 ∧
      backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧
      backCarry q N i=1 ∧ carry q (i+1)=1)) := by
  have hPred : i-1+1=i := by omega
  have hBounds := two_nongrowing_zero_high_zero_bounds
    d u r N i hd hu hr (by omega) hDNG hUNG
    (hDU i (by omega)) (hUR i (by omega)) (by omega) (by omega)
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

#print axioms third_future_nine_return

theorem third_future_after_nine_profiles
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
    (hLow : carry d i=0 ∧ carry u i=1 ∧ carry r i=0 ∧
      carry s i=1 ∧ carry v i=1)
    (hBack : backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0)
    (hMode :
      (q (i-1)=3 ∧ carry q i=0 ∧ backCarry d N i=0 ∧
        backCarry u N i=1 ∧ backCarry r N i=1) ∨
      (q (i-1)=12 ∧ carry q i=1 ∧ backCarry d N i=1 ∧
        backCarry u N i=0 ∧ backCarry r N i=0))
    (hResidue : s i%5≠2 ∧ s i%5≠3) :
    v i=9 ∧ (s i=4 ∨ s i=9) ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry v (i+1)=1 ∧
    (q (i-1)=3 → 7≤d i ∧ d i≤9 ∧
      ((d i=7 ∧ u i=14 ∧ r i=10 ∧ q i=1 ∧ s i=4 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ carry s (i+1)=0) ∨
       (d i=8 ∧ u i=16 ∧ r i=13 ∧ q i=6 ∧ s i=9 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=0 ∧ carry s (i+1)=1) ∨
       (d i=8 ∧ u i=17 ∧ r i=15 ∧ q i=10 ∧ s i=4 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=0) ∨
       (d i=9 ∧ u i=18 ∧ r i=17 ∧ q i=15 ∧ s i=9 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry d (i+1)=0 ∧ carry u (i+1)=1 ∧ carry r (i+1)=1 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1))) ∧
    (q (i-1)=12 → 10≤d i ∧ d i≤11 ∧
      ((d i=10 ∧ u i=1 ∧ r i=3 ∧ q i=6 ∧ s i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=0 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=0 ∧ carry s (i+1)=1) ∨
       (d i=11 ∧ u i=2 ∧ r i=5 ∧ q i=10 ∧ s i=4 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧ backCarry q N i=1 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=1 ∧ carry s (i+1)=0) ∨
       (d i=11 ∧ u i=3 ∧ r i=7 ∧ q i=15 ∧ s i=9 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1 ∧ backCarry q N i=1 ∧ carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=0 ∧ carry q (i+1)=1 ∧ carry s (i+1)=1))) := by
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
  rcases hMode with hThree | hTwelve
  · have hQPreviousBack : backCarry q N (i-1)=0 := by omega
    have hSCases : s i=4 ∨ s i=9 := by omega
    have hQCases : q i=1 ∨ q i=6 ∨ q i=10 ∨ q i=15 := by omega
    rcases hQCases with hOne | hSix | hTen | hFifteen <;> omega
  · have hQPreviousBack : backCarry q N (i-1)=1 := by omega
    have hSCases : s i=4 ∨ s i=9 := by omega
    have hQCases : q i=6 ∨ q i=10 ∨ q i=15 := by omega
    rcases hQCases with hSix | hTen | hFifteen <;> omega

#print axioms third_future_after_nine_profiles

theorem three_growing_fourteen_fifteen_next_corridor
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent : (f i=14 ∧ a i=4 ∧ e i=14) ∨
      (f i=15 ∧ a i=5 ∧ e i=15))
    (hNextLow : carry f (i+1)=1 ∧ carry a (i+1)=0 ∧ carry e (i+1)=1)
    (hBack : backCarry f L i=1 ∧ backCarry a (L+1) i=0 ∧
      backCarry e (L+2) i=1)
    (hDBounds : (f i=14 → 7≤d (i+1) ∧ d (i+1)≤9) ∧
      (f i=15 → 10≤d (i+1) ∧ d (i+1)≤11)) :
    7≤a (i+1) ∧ a (i+1)≤9 ∧ 11≤e (i+1) ∧ e (i+1)≤14 ∧
    backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧
    carry a (i+2)=0 ∧ carry e (i+2)=1 ∧
    carry f (i+2)=backCarry f L (i+1) ∧
    (f i=14 →
      (f (i+1)=2 ∨ f (i+1)=3 ∨ f (i+1)=4 ∨
       f (i+1)=11 ∨ f (i+1)=12 ∨ f (i+1)=13) ∧
      a (i+1)=d (i+1) ∧ e (i+1)=d (i+1)+4 ∧
      f (i+1)+5=d (i+1)+9*backCarry f L (i+1)) ∧
    (f i=15 →
      (f (i+1)=2 ∨ f (i+1)=3 ∨ f (i+1)=11 ∨ f (i+1)=12) ∧
      a (i+1)+2=d (i+1) ∧ e (i+1)=d (i+1)+3 ∧
      f (i+1)+8=d (i+1)+9*backCarry f L (i+1)) := by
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
  rcases hCurrent with hFourteen | hFifteen
  · have hBounds := hDBounds.1 hFourteen.1
    have hEBackNext : backCarry e (L+2) (i+1)=1 := by omega
    have hANextBounds : 7≤a (i+1) ∧ a (i+1)≤9 := by omega
    have hABackNext : backCarry a (L+1) (i+1)=0 := by omega
    omega
  · have hBounds := hDBounds.2 hFifteen.1
    have hEBackNext : backCarry e (L+2) (i+1)=1 := by omega
    have hANextBounds : 8≤a (i+1) ∧ a (i+1)≤9 := by omega
    have hABackNext : backCarry a (L+1) (i+1)=0 := by omega
    omega

#print axioms three_growing_fourteen_fifteen_next_corridor

theorem three_growing_one_branch_next_corridor
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent :
      (f i=3 ∧ a i=4 ∧ e i=5 ∧ backCarry f L i=0) ∨
      (f i=4 ∧ a i=5 ∧ e i=6 ∧ backCarry f L i=0) ∨
      (f i=12 ∧ a i=4 ∧ e i=5 ∧ backCarry f L i=1) ∨
      (f i=13 ∧ a i=5 ∧ e i=6 ∧ backCarry f L i=1))
    (hNextLow : carry f (i+1)=backCarry f L i ∧
      carry a (i+1)=0 ∧ carry e (i+1)=0)
    (hBack : backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=0)
    (hDBounds : ((f i=3 ∨ f i=12) → 7≤d (i+1) ∧ d (i+1)≤9) ∧
      ((f i=4 ∨ f i=13) → 10≤d (i+1) ∧ d (i+1)≤11)) :
    7≤a (i+1) ∧ a (i+1)≤9 ∧ 11≤e (i+1) ∧ e (i+1)≤14 ∧
    backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧
    carry a (i+2)=0 ∧ carry e (i+2)=1 ∧
    carry f (i+2)=backCarry f L (i+1) ∧
    ((f i=3 ∨ f i=12) →
      (f (i+1)=4 ∨ f (i+1)=5 ∨ f (i+1)=6 ∨
       f (i+1)=13 ∨ f (i+1)=14 ∨ f (i+1)=15) ∧
      a (i+1)=d (i+1) ∧ e (i+1)=d (i+1)+4 ∧
      f (i+1)+3=d (i+1)+9*backCarry f L (i+1)) ∧
    ((f i=4 ∨ f i=13) →
      (f (i+1)=4 ∨ f (i+1)=5 ∨ f (i+1)=13 ∨ f (i+1)=14) ∧
      a (i+1)+2=d (i+1) ∧ e (i+1)=d (i+1)+3 ∧
      f (i+1)+6=d (i+1)+9*backCarry f L (i+1)) := by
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
  rcases hCurrent with hThree | hFour | hTwelve | hThirteen
  · have hBounds := hDBounds.1 (Or.inl hThree.1)
    have hEBackNext : backCarry e (L+2) (i+1)=1 := by omega
    have hANextBounds : 7≤a (i+1) ∧ a (i+1)≤9 := by omega
    have hABackNext : backCarry a (L+1) (i+1)=0 := by omega
    omega
  · have hBounds := hDBounds.2 (Or.inl hFour.1)
    have hEBackNext : backCarry e (L+2) (i+1)=1 := by omega
    have hANextBounds : 8≤a (i+1) ∧ a (i+1)≤9 := by omega
    have hABackNext : backCarry a (L+1) (i+1)=0 := by omega
    omega
  · have hBounds := hDBounds.1 (Or.inr hTwelve.1)
    have hEBackNext : backCarry e (L+2) (i+1)=1 := by omega
    have hANextBounds : 7≤a (i+1) ∧ a (i+1)≤9 := by omega
    have hABackNext : backCarry a (L+1) (i+1)=0 := by omega
    omega
  · have hBounds := hDBounds.2 (Or.inr hThirteen.1)
    have hEBackNext : backCarry e (L+2) (i+1)=1 := by omega
    have hANextBounds : 8≤a (i+1) ∧ a (i+1)≤9 := by omega
    have hABackNext : backCarry a (L+1) (i+1)=0 := by omega
    omega

#print axioms three_growing_one_branch_next_corridor

end P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts
