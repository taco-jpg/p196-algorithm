import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet

/-! SOURCE_ONLY_UNCOMPILED. Retained previous F/A/E nine/fourteen/ten and current F at most nine. Actual reflected carries force F=A=nine. The existing previous-nine obstruction supplies reflected A zero, after which the actual growers give E=four,D=five. Later reflected E remains free. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth
namespace P196.Direct196Nongrowth.SevenFourNineFourteenBounded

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

private theorem small_one_back_nine
    (f fn fbn : Nat)
    (hSmall : f≤9) (hNextBit : fbn≤1)
    (hLo : 10*fn≤f) (hBackLo : 10≤f+fbn) :
    f=9 ∧ fn=0 ∧ fbn=1 := by
  omega

private theorem zero_back_nine_next
    (a an abn : Nat)
    (hA : a=9) (hAN : an≤1)
    (hHi : a+1≤10*an+9) (hBackHi : a+abn≤9) :
    an=1 ∧ abn=0 := by
  omega

private theorem four_current_zero_carries
    (e en eb ebn : Nat)
    (hE : e=4) (hEBN : ebn≤1)
    (hLo : 10*en≤e+1) (hBackLo : 10*eb≤e+ebn) :
    en=0 ∧ eb=0 := by
  omega

theorem three_growing_nine_fourteen_bounded
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e)
    (hRoom : 0<i ∧ i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : ∀ r, r<N → nextColumns f N r=a r)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : nextColumns e (N+2) i=d i)
    (hPrevious : f (i-1)=9 ∧ a (i-1)=14 ∧ e (i-1)=10)
    (hLow : carry f i=0 ∧ carry a i=1 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=1 ∧
      backCarry a (N+1) (i-1)=1 ∧ backCarry e (N+2) (i-1)=1)
    (hSmall : f i≤9) :
    f i=9 ∧ a i=9 ∧ e i=4 ∧ d i=5 ∧
    carry f (i+1)=0 ∧ carry a (i+1)=1 ∧ carry e (i+1)=0 ∧
    backCarry f N i=1 ∧ backCarry f N (i+1)=1 ∧
    backCarry a (N+1) i=0 ∧ backCarry a (N+1) (i+1)=0 ∧
    backCarry e (N+2) i=0 := by
  obtain ⟨hFP,hAP,hEP⟩ := hPrevious
  obtain ⟨hFL,hAL,hEL⟩ := hLow
  obtain ⟨hFBP,hABP,hEBP⟩ := hBackPrevious
  have hiA : i<N+1 := Nat.lt_trans hRoom.2 (Nat.lt_succ_self N)
  have hiE : i<N+2 := Nat.lt_trans hiA (Nat.lt_succ_self (N+1))
  have hFCol := column_constraints f N i hf hRoom.2
  have hACol := column_constraints a (N+1) i ha hiA
  have hECol := column_constraints e (N+2) i he hiE
  have hIndex : i-1+1=i := by omega
  have hPrevEq := back_column_equation f N (i-1) hf.2.2.2.1 (by omega)
  rw [hIndex,hFP,hFBP] at hPrevEq
  have hFBackBit := hFCol.2.2.2.1
  have hFB : backCarry f N i=1 := by omega
  have hFLo : 10*carry f (i+1)≤f i := by
    simpa only [hFL,Nat.add_zero] using hFCol.2.2.2.2.2.1
  have hFBackLo : 10≤f i+backCarry f N (i+1) := by
    simpa only [hFB,Nat.mul_one] using hFCol.2.2.2.2.2.2.2.1
  have hFRow := small_one_back_nine
    (f i) (carry f (i+1)) (backCarry f N (i+1))
    hSmall hFCol.2.2.2.2.1 hFLo hFBackLo
  obtain ⟨hFNine,hFLNext,hFBNext⟩ := hFRow
  have eF := growing_balance f N i hf hRoom.1 hRoom.2 hFG
  rw [hFA i hRoom.2,hFP,hFL,hFBP,hFB,hFNine,hFLNext] at eF
  have hANine : a i=9 := by omega
  have hAB : backCarry a (N+1) i=0 := by
    by_cases hZero : backCarry a (N+1) i=0
    · exact hZero
    · have hABBit := hACol.2.2.2.1
      have hOne : backCarry a (N+1) i=1 := by omega
      exact False.elim
        (GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
          f a N i hf ha hRoom.1 hRoom.2 hFG hFA hFP hFBP hFL hOne)
  have hAHi : a i+1≤10*carry a (i+1)+9 := by
    simpa only [hAL] using hACol.2.2.2.2.2.2.1
  have hABHi : a i+backCarry a (N+1) (i+1)≤9 := by
    simpa only [hAB,Nat.mul_zero,Nat.zero_add] using hACol.2.2.2.2.2.2.2.2
  have hARow := zero_back_nine_next
    (a i) (carry a (i+1)) (backCarry a (N+1) (i+1))
    hANine hACol.2.2.1 hAHi hABHi
  obtain ⟨hALNext,hABNext⟩ := hARow
  have eA := growing_balance a (N+1) i ha hRoom.1 hiA hAG
  rw [hAE,hAP,hAL,hABP,hAB,hANine,hALNext] at eA
  have hEFour : e i=4 := by omega
  have hELo : 10*carry e (i+1)≤e i+1 := by
    simpa only [hEL] using hECol.2.2.2.2.2.1
  have hERow := four_current_zero_carries
    (e i) (carry e (i+1)) (backCarry e (N+2) i) (backCarry e (N+2) (i+1))
    hEFour hECol.2.2.2.2.1 hELo hECol.2.2.2.2.2.2.2.1
  obtain ⟨hELNext,hEB⟩ := hERow
  have eE := growing_balance e (N+2) i he hRoom.1 hiE hEG
  rw [hED,hEP,hEL,hEBP,hEB,hEFour,hELNext] at eE
  have hDFive : d i=5 := by omega
  exact ⟨hFNine,hANine,hEFour,hDFive,hFLNext,hALNext,hELNext,
    hFB,hFBNext,hAB,hABNext,hEB⟩

#print axioms three_growing_nine_fourteen_bounded
end P196.Direct196Nongrowth.SevenFourNineFourteenBounded
