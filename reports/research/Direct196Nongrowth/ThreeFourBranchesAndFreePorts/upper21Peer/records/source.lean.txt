import P196.Direct196Nongrowth.SevenFourNineThirteenSmallFollowing

/-! SOURCE_ONLY_UNCOMPILED. Reuse the existing two-growing profile on previous F/A/E nine/thirteen/nine, lower zero/one/one and previous reflected zero/one/one. The exact E-to-D growth yields D+5=F and D at most four. Current D reflected and next lower zero follow from actual small-column constraints; later reflected ports remain free. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.SevenFourNineThirteenUpperFollowing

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

theorem three_growing_nine_thirteen_one_profiles
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hRoom : 0<i ∧ i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrevious : f (i-1)=9 ∧ a (i-1)=13 ∧ e (i-1)=9)
    (hLow : carry f i=0 ∧ carry a i=1 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=0 ∧
      backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=1)
    (hSmall : f i≤9) :
    5≤f i ∧ a i=f i+9 ∧ e i=f i+4 ∧ d i+5=f i ∧ d i≤4 ∧
    carry f (i+1)=0 ∧ carry a (i+1)=1 ∧ carry e (i+1)=1 ∧
    backCarry f N i=0 ∧ backCarry a (N+1) i=1 ∧ backCarry e (N+2) i=1 ∧
    carry d (i+1)=0 ∧ backCarry d (N+3) i=0 := by
  obtain ⟨hFP,hAP,hEP⟩ := hPrevious
  obtain ⟨hFL,hAL,hEL⟩ := hLow
  obtain ⟨hFBP,hABP,hEBP⟩ := hBackPrevious
  have hBase :=
    SevenFourNineThirteenSmallFollowing.two_growing_nine_thirteen_small_profiles
      f a e N i hf ha he hRoom hFG hAG hFA hAE
      ⟨hFP,hAP⟩ ⟨hFL,hAL⟩ ⟨hFBP,hABP⟩ hSmall
  obtain ⟨hFLNext,hA,hALNext,hEBase,_hSmallZero,hSmallOne⟩ := hBase
  have hIndex : i-1+1=i := by omega
  have hPrevF := column_constraints f N (i-1) hf (by omega)
  rw [hIndex] at hPrevF
  have hFBack : backCarry f N i=0 := by omega
  have hPrevE := column_constraints e (N+2) (i-1) he (by omega)
  rw [hIndex] at hPrevE
  have hEBack : backCarry e (N+2) i=1 := by omega
  have hLower : 5≤f i := hSmallOne hEBack
  have hACurrent := column_constraints a (N+1) i ha (by omega)
  have hABack : backCarry a (N+1) i=1 := by omega
  have hE : e i=f i+4 := by omega
  have hECurrent := column_constraints e (N+2) i he (by omega)
  have hELNext : carry e (i+1)=1 := by omega
  have hGrowing := growing_balance e (N+2) i he hRoom.1 (by omega) hEG
  rw [hED,hELNext,hEBP,hEP,hEL,hEBack] at hGrowing
  have hD : d i+5=f i := by omega
  have hDUpper : d i≤4 := by omega
  have hDCurrent := column_constraints d (N+3) i hd (by omega)
  have hDLNext : carry d (i+1)=0 := by omega
  have hDBack : backCarry d (N+3) i=0 := by omega
  exact ⟨hLower,hA,hE,hD,hDUpper,hFLNext,hALNext,hELNext,hFBack,hABack,hEBack,hDLNext,hDBack⟩

#print axioms three_growing_nine_thirteen_one_profiles
end P196.Direct196Nongrowth.SevenFourNineThirteenUpperFollowing
