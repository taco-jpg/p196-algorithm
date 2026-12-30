import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. A current D two after the retained reflected001 frame and previous Q seventeen forces the next D reflected bit one unless current S is eight. A separate three-growing seven/sixteen/eleven frame with current D at least nine has exactly four correlated F/A/E/D rows. All after bits not determined by actual equations remain free; no next S guard is used. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.SevenFourSevenFollowing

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

theorem two_seventeen_not_eight_next_ports
    (d u r q s : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u)
    (hr : Admissible L r) (hq : Admissible L q)
    (hRoom : 0<i ∧ i+1<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hRNG : carry r L=0) (hQG : carry q L=1)
    (hDU : nextColumns d L i=u i)
    (hUR : nextColumns u L i=r i)
    (hRQ : nextColumns r L i=q i)
    (hQS : nextColumns q L i=s i)
    (hPreviousQ : q (i-1)=17) (hTwo : d i=2)
    (hLower : carry d i=0 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d L i=0 ∧ backCarry u L i=0 ∧ backCarry r L i=1)
    (hNoEight : s i≠8) :
    backCarry d L (i+1)=1 ∧ 9≤d (i+1) ∧ u i=5 ∧
    r i=10+backCarry u L (i+1) ∧
    q i=1+2*backCarry u L (i+1)+backCarry r L (i+1) ∧
    s i=9+2*backCarry u L (i+1)+backCarry r L (i+1) ∧
    carry q (i+1)=0 ∧ backCarry q L i=0 := by
  obtain ⟨hDL,hUL,hRL,hQL⟩ := hLower
  obtain ⟨hDB,hUB,hRB⟩ := hBack
  have hi : i<L := by omega
  have hiP : i-1<L := by omega
  have hDC := column_constraints d L i hd hi
  have hDNC := column_constraints d L (i+1) hd hRoom.2
  have hUC := column_constraints u L i hu hi
  have hRC := column_constraints r L i hr hi
  have hQC := column_constraints q L i hq hi
  have hQPC := column_constraints q L (i-1) hq hiP
  have hDLNext : carry d (i+1)=0 := by omega
  have eDU := nongrowing_balance d L i hd hi hDNG
  rw [hDU,hTwo,hDL,hDLNext,hDB] at eDU
  change u i=4+backCarry d L (i+1) at eDU
  have hUHi : u i≤5 := by omega
  have hULNext : carry u (i+1)=0 := by omega
  have eUR := nongrowing_balance u L i hu hi hUNG
  rw [hUR,hUL,hULNext,hUB] at eUR
  change r i=2*u i+backCarry u L (i+1) at eUR
  have hRLo : 9≤r i := by omega
  have hRLNext : carry r (i+1)=1 := by omega
  have eRQ := nongrowing_balance r L i hr hi hRNG
  rw [hRQ,hRL,hRLNext,hRB] at eRQ
  have hQPB : backCarry q L (i-1)=1 := by omega
  have eQS := growing_balance q L i hq hRoom.1 hi hQG
  rw [hQS,hPreviousQ,hQL,hQPB] at eQS
  have hDBNext : backCarry d L (i+1)=1 := by
    by_cases hZero : backCarry d L (i+1)=0
    · have hUFour : u i=4 := by omega
      have hRNine : r i=9 := by omega
      have hRBN : backCarry r L (i+1)=1 := by omega
      have hQZero : q i=0 := by omega
      have hQLNext : carry q (i+1)=0 := by omega
      have hQB : backCarry q L i=0 := by omega
      have hSEight : s i=8 := by omega
      exact False.elim (hNoEight hSEight)
    · omega
  have hDNextLo : 9≤d (i+1) := by omega
  have hUFive : u i=5 := by omega
  have hRExact : r i=10+backCarry u L (i+1) := by omega
  have hQExact :
      q i=1+2*backCarry u L (i+1)+backCarry r L (i+1) := by omega
  have hQLNext : carry q (i+1)=0 := by omega
  have hQB : backCarry q L i=0 := by omega
  have hSExact :
      s i=9+2*backCarry u L (i+1)+backCarry r L (i+1) := by omega
  exact ⟨hDBNext,hDNextLo,hUFive,hRExact,hQExact,hSExact,hQLNext,hQB⟩


theorem three_growing_seven_sixteen_eleven_large_profiles
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e)
    (hRoom : 0<i ∧ i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrevious : f (i-1)=7 ∧ a (i-1)=16 ∧ e (i-1)=11)
    (hLower : carry f i=0 ∧ carry a i=1 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=0 ∧
      backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=1)
    (hDLower : 9≤d i) :
    carry a (i+1)=1 ∧ backCarry a (N+1) i=1 ∧
    carry e (i+1)=0 ∧ backCarry e (N+2) i=0 ∧
    ((f i=2 ∧ a i=9 ∧ e i=7 ∧ d i=9 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
     (f i=3 ∧ a i=10 ∧ e i=8 ∧ d i=10 ∧ carry f (i+1)=0 ∧ backCarry f N i=0) ∨
     (f i=11 ∧ a i=9 ∧ e i=7 ∧ d i=9 ∧ carry f (i+1)=1 ∧ backCarry f N i=1) ∨
     (f i=12 ∧ a i=10 ∧ e i=8 ∧ d i=10 ∧ carry f (i+1)=1 ∧ backCarry f N i=1)) := by
  obtain ⟨hFPrev,hAPrev,hEPrev⟩ := hPrevious
  obtain ⟨hFL,hAL,hEL⟩ := hLower
  obtain ⟨hFBPrev,hABPrev,hEBPrev⟩ := hBackPrevious
  have hFC := column_constraints f N i hf hRoom.2
  have hAC := column_constraints a (N+1) i ha (by omega)
  have hEC := column_constraints e (N+2) i he (by omega)
  have eFA := growing_balance f N i hf hRoom.1 hRoom.2 hFG
  have eAE := growing_balance a (N+1) i ha hRoom.1 (by omega) hAG
  have eED := growing_balance e (N+2) i he hRoom.1 (by omega) hEG
  rw [hFA,hFPrev,hFL,hFBPrev] at eFA
  rw [hAE,hAPrev,hAL,hABPrev] at eAE
  rw [hED,hEPrev,hEL,hEBPrev] at eED
  have hABounds : 7≤a i ∧ a i≤17 := by
    by_cases hZero : carry f (i+1)=0
    · constructor <;> omega
    · have hOne : carry f (i+1)=1 := by omega
      constructor <;> omega
  have hEHi : e i≤15 := by
    by_cases hZero : carry a (i+1)=0
    · omega
    · have hOne : carry a (i+1)=1 := by omega
      omega
  have hELNext : carry e (i+1)=0 := by omega
  have hEB : backCarry e (N+2) i=0 := by omega
  have hEBounds : 7≤e i ∧ e i≤8 := by constructor <;> omega
  have hALNext : carry a (i+1)=1 := by omega
  have hAB : backCarry a (N+1) i=1 := by omega
  have hACases : a i=9 ∨ a i=10 := by omega
  refine ⟨hALNext,hAB,hELNext,hEB,?_⟩
  by_cases hZero : carry f (i+1)=0
  · have hFB : backCarry f N i=0 := by omega
    rcases hACases with hNine | hTen
    · exact Or.inl ⟨by omega,hNine,by omega,by omega,hZero,hFB⟩
    · exact Or.inr (Or.inl ⟨by omega,hTen,by omega,by omega,hZero,hFB⟩)
  · have hOne : carry f (i+1)=1 := by omega
    have hFB : backCarry f N i=1 := by omega
    rcases hACases with hNine | hTen
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,hNine,by omega,by omega,hOne,hFB⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,hTen,by omega,by omega,hOne,hFB⟩))


#print axioms two_seventeen_not_eight_next_ports
#print axioms three_growing_seven_sixteen_eleven_large_profiles
end P196.Direct196Nongrowth.SevenFourSevenFollowing
