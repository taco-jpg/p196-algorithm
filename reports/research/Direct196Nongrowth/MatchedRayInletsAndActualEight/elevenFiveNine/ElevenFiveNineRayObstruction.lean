import P196.Direct196Nongrowth.GrowingMatchedNineZeroRay

/-! SOURCE_ONLY_UNCOMPILED. Exact conditional inlet to the admitted reflected-zero nine ray. No guard or actual-orbit assertion is added. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ElevenFiveNineRayObstruction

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

private theorem narrow_eleven_input_four
    (f a fn fb fbn : Nat)
    (_hF : f=2 ∨ f=11) (_hFB : fb≤1) (_hFBN : fbn≤1)
    (_hLo : 10*fn≤f+1) (_hHi : f+1≤10*fn+9)
    (_hBackLo : 10*fb≤f+fbn) (_hBackHi : f+fbn≤10*fb+9)
    (_hEq : a+10*(fn+1)=f+12+fb) :
    a=4 := by
  rcases _hF with hTwo | hEleven <;> omega

private theorem narrow_four_previous_five_nine
    (e an ab abn : Nat)
    (_hABN : abn≤1)
    (_hLo : 10*an≤4) (_hHi : 4≤10*an+9)
    (_hBack : 10*ab≤4+abn)
    (_hEq : e+10*an=9+ab) :
    e=9 := by
  omega

private theorem narrow_nine_previous_nine_nine
    (d en : Nat)
    (_hLo : 10*en≤10) (_hHi : 10≤10*en+9)
    (_hEq : d+10*en=19) :
    d=9 := by
  omega

private theorem narrow_positive_bit_one
    (x : Nat) (_hBound : x≤1) (_hPositive : 0<x) : x=1 := by
  omega

theorem three_growing_eleven_five_nine_zero_back_impossible
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : ∀ j, j<N+3 → nextColumns e (N+2) j=d j)
    (hPrev : f (i-1)=11 ∧ a (i-1)=5 ∧ e (i-1)=9)
    (hLow : carry f i=1 ∧ carry a i=0 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=1 ∧
      backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=0)
    (hF : f i=2 ∨ f i=11)
    (hDBack : backCarry d (N+3) i=0) :
    False := by
  rcases hPrev with ⟨hFP,hAP,hEP⟩
  rcases hLow with ⟨hFL,hAL,hEL⟩
  rcases hBackPrevious with ⟨hFBP,hABP,hEBP⟩
  have hiA : i<N+1 := Nat.lt_trans hi (Nat.lt_succ_self N)
  have hiE : i<N+2 := Nat.lt_trans hiA (Nat.lt_succ_self (N+1))
  have hiD : i<N+3 := Nat.lt_trans hiE (Nat.lt_succ_self (N+2))
  have hiEPrev : i-1<N+2 :=
    Nat.lt_of_le_of_lt (Nat.sub_le i 1) hiE
  have hPrevSucc : i-1+1=i := Nat.sub_add_cancel (Nat.succ_le_of_lt hi0)
  have hFCol := column_constraints f N i hf hi
  have hACol := column_constraints a (N+1) i ha hiA
  have hECol := column_constraints e (N+2) i he hiE
  have hEPrevCol := column_constraints e (N+2) (i-1) he hiEPrev
  have hFEq := growing_balance f N i hf hi0 hi hFG
  have hAEq := growing_balance a (N+1) i ha hi0 hiA hAG
  have hEEq := growing_balance e (N+2) i he hi0 hiE hEG
  have hFLo : 10*carry f (i+1)≤f i+1 := by
    simpa only [hFL] using hFCol.2.2.2.2.2.1
  have hFHi : f i+1≤10*carry f (i+1)+9 := by
    simpa only [hFL] using hFCol.2.2.2.2.2.2.1
  have hFEq' : a i+10*(carry f (i+1)+1)=f i+12+backCarry f N i := by
    simpa only [hFA,hFP,hFL,hFBP] using hFEq
  have hAFour : a i=4 :=
    narrow_eleven_input_four (f i) (a i) (carry f (i+1))
      (backCarry f N i) (backCarry f N (i+1))
      hF hFCol.2.2.2.1 hFCol.2.2.2.2.1 hFLo hFHi
      hFCol.2.2.2.2.2.2.2.1 hFCol.2.2.2.2.2.2.2.2 hFEq'
  have hALo : 10*carry a (i+1)≤4 := by
    simpa only [hAFour,hAL,Nat.add_zero] using hACol.2.2.2.2.2.1
  have hAHi : 4≤10*carry a (i+1)+9 := by
    simpa only [hAFour,hAL,Nat.add_zero] using hACol.2.2.2.2.2.2.1
  have hABack : 10*backCarry a (N+1) i≤4+backCarry a (N+1) (i+1) := by
    simpa only [hAFour] using hACol.2.2.2.2.2.2.2.1
  have hAEq' : e i+10*carry a (i+1)=9+backCarry a (N+1) i := by
    simpa only [hAE,hAP,hAL,hABP,hAFour,Nat.add_zero] using hAEq
  have hENine : e i=9 :=
    narrow_four_previous_five_nine (e i) (carry a (i+1))
      (backCarry a (N+1) i) (backCarry a (N+1) (i+1))
      hACol.2.2.2.2.1 hALo hAHi hABack hAEq'
  have hEBackWindow : 9+backCarry e (N+2) i≤9 := by
    simpa only [hEP,hEBP,hPrevSucc,Nat.mul_zero,Nat.zero_add]
      using hEPrevCol.2.2.2.2.2.2.2.2
  have hEBack : backCarry e (N+2) i=0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left hEBackWindow)
  have hELo : 10*carry e (i+1)≤10 := by
    simpa only [hENine,hEL] using hECol.2.2.2.2.2.1
  have hEHi : 10≤10*carry e (i+1)+9 := by
    simpa only [hENine,hEL] using hECol.2.2.2.2.2.2.1
  have hEEq' : d i+10*carry e (i+1)=19 := by
    simpa only [hED i hiD,hEP,hEL,hEBP,hENine,hEBack,Nat.add_zero] using hEEq
  have hDNine : d i=9 :=
    narrow_nine_previous_nine_nine (d i) (carry e (i+1)) hELo hEHi hEEq'
  exact P196.Direct196Nongrowth.GrowingMatchedNineZeroRay.growing_matched_nine_zero_ray_impossible
    e d (N+2) i he hd hiE hEG hED hENine hDNine hEL hEBack hDBack

theorem three_growing_eleven_five_nine_reflected_one
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : ∀ j, j<N+3 → nextColumns e (N+2) j=d j)
    (hPrev : f (i-1)=11 ∧ a (i-1)=5 ∧ e (i-1)=9)
    (hLow : carry f i=1 ∧ carry a i=0 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=1 ∧
      backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=0)
    (hF : f i=2 ∨ f i=11) :
    backCarry d (N+3) i=1 := by
  have hBound : backCarry d (N+3) i≤1 := back_bit d (N+3) i hd
  have hNonzero : backCarry d (N+3) i≠0 := by
    intro hZero
    exact three_growing_eleven_five_nine_zero_back_impossible
      f a e d N i hf ha he hd hi0 hi hFG hAG hEG hFA hAE hED
      hPrev hLow hBackPrevious hF hZero
  exact narrow_positive_bit_one (backCarry d (N+3) i) hBound (Nat.pos_of_ne_zero hNonzero)

end P196.Direct196Nongrowth.ElevenFiveNineRayObstruction
