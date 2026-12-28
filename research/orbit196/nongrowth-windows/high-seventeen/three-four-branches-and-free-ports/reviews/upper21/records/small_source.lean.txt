import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Two actual growing maps with previous F/A nine/thirteen and retained carries. The next E reflected bit remains conditional; no future guard or tail is assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.SevenFourNineThirteenSmallFollowing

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

private theorem nine_thirteen_small_point
    (f a e fn an ab eb ebn : Nat)
    (hSmall : f≤9) (hAN : an≤1) (hAB : ab≤1) (hEBN : ebn≤1)
    (hFLo : 10*fn≤f) (hAHi : a+1≤10*an+9)
    (hABHi : a≤10*ab+9)
    (hEBLo : 10*eb≤e+ebn) (hEBHi : e+ebn≤10*eb+9)
    (hFA : a+10*fn=f+9) (hAE : e+10*(an+1)=a+14+ab) :
    fn=0 ∧ a=f+9 ∧ an=1 ∧ e=f+3+ab ∧
    (eb=0 → f≤5) ∧ (eb=1 → 5≤f) := by
  have hFN : fn=0 := by omega
  have hA : a=f+9 := by omega
  have hANOne : an=1 := by omega
  have hE : e=f+3+ab := by omega
  refine ⟨hFN,hA,hANOne,hE,?_,?_⟩
  · intro hZero
    by_cases hAtMost : f≤5
    · exact hAtMost
    · have hF6 : 6≤f := by omega
      have hABOne : ab=1 := by omega
      omega
  · intro hOne
    omega

theorem two_growing_nine_thirteen_small_profiles
    (f a e : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e)
    (hRoom : 0<i ∧ i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hPrevious : f (i-1)=9 ∧ a (i-1)=13)
    (hLow : carry f i=0 ∧ carry a i=1)
    (hBackPrevious : backCarry f N (i-1)=0 ∧ backCarry a (N+1) (i-1)=1)
    (hSmall : f i≤9) :
    carry f (i+1)=0 ∧ a i=f i+9 ∧ carry a (i+1)=1 ∧
    e i=f i+3+backCarry a (N+1) i ∧
    (backCarry e (N+2) i=0 → f i≤5) ∧
    (backCarry e (N+2) i=1 → 5≤f i) := by
  obtain ⟨hFP,hAP⟩ := hPrevious
  obtain ⟨hFL,hAL⟩ := hLow
  obtain ⟨hFBP,hABP⟩ := hBackPrevious
  have hiA : i<N+1 := Nat.lt_trans hRoom.2 (Nat.lt_succ_self N)
  have hiE : i<N+2 := Nat.lt_trans hiA (Nat.lt_succ_self (N+1))
  have hIndex : i-1+1=i := by omega
  have hPrevEq := back_column_equation f N (i-1) hf.2.2.2.1 (by omega)
  have hPrevBound : backOutput f N (i-1)≤9 := output_bounded f (N-1-(i-1))
  rw [hIndex,hFP,hFBP] at hPrevEq
  have hFB : backCarry f N i=0 := by omega
  have hFCol := column_constraints f N i hf hRoom.2
  have hACol := column_constraints a (N+1) i ha hiA
  have hECol := column_constraints e (N+2) i he hiE
  have eF := growing_balance f N i hf hRoom.1 hRoom.2 hFG
  have eA := growing_balance a (N+1) i ha hRoom.1 hiA hAG
  rw [hFA,hFP,hFL,hFBP,hFB] at eF
  rw [hAE,hAP,hAL,hABP] at eA
  have hFLo : 10*carry f (i+1)≤f i := by
    simpa only [hFL,Nat.add_zero] using hFCol.2.2.2.2.2.1
  have hAHi : a i+1≤10*carry a (i+1)+9 := by
    simpa only [hAL] using hACol.2.2.2.2.2.2.1
  have hABHi : a i≤10*backCarry a (N+1) i+9 := by
    have h := hACol.2.2.2.2.2.2.2.2
    omega
  have eF' : a i+10*carry f (i+1)=f i+9 := by
    simpa only [Nat.add_zero] using eF
  have eA' : e i+10*(carry a (i+1)+1)=a i+14+backCarry a (N+1) i := by
    omega
  exact nine_thirteen_small_point
    (f i) (a i) (e i) (carry f (i+1)) (carry a (i+1))
    (backCarry a (N+1) i) (backCarry e (N+2) i) (backCarry e (N+2) (i+1))
    hSmall hACol.2.2.1 hACol.2.2.2.1 hECol.2.2.2.2.1
    hFLo hAHi hABHi hECol.2.2.2.2.2.2.2.1 hECol.2.2.2.2.2.2.2.2 eF' eA'

#print axioms two_growing_nine_thirteen_small_profiles
end P196.Direct196Nongrowth.SevenFourNineThirteenSmallFollowing
