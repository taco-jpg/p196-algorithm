import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Two exact SAME-row consequences of the retained D eleven/four branch. The earlier nongrowing rows force Q previous ten. An exact seventeen/ten growing pair with S before eleven and current S nine forces the following lower S carry one. No following coefficient, guard, or unassigned reflected-after carry is added. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap

namespace Direct196Nongrowth.ElevenFourPreviousTenLower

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

theorem eleven_four_previous_ten_profile
    (d u r q : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u) (hr : Admissible L r)
    (hRoom : 0<i ∧ i<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0) (hRNG : carry r L=0)
    (hDUP : nextColumns d L (i-1)=u (i-1))
    (hURP : nextColumns u L (i-1)=r (i-1))
    (hRQP : nextColumns r L (i-1)=q (i-1))
    (hDPrevious : d (i-1)=11) (hDCurrent : d i=4)
    (hPreviousLow : carry d (i-1)=0 ∧ carry u (i-1)=0 ∧ carry r (i-1)=1)
    (hUBack : backCarry u L i=0) (hRCurrent : r i=18) :
    u (i-1)=2 ∧ r (i-1)=4 ∧ q (i-1)=10 ∧
    carry d i=1 ∧ carry u i=0 ∧ carry r i=0 ∧
    backCarry d L (i-1)=1 ∧ backCarry d L i=0 ∧
    backCarry u L (i-1)=0 ∧ backCarry r L (i-1)=0 := by
  have hStep : i-1+1=i := by omega
  have hDP := column_constraints d L (i-1) hd (by omega)
  have hDC := column_constraints d L i hd hRoom.2
  have hUP := column_constraints u L (i-1) hu (by omega)
  have hRP := column_constraints r L (i-1) hr (by omega)
  have hRC := column_constraints r L i hr hRoom.2
  have hDU := nongrowing_balance d L (i-1) hd (by omega) hDNG
  have hUR := nongrowing_balance u L (i-1) hu (by omega) hUNG
  have hRQ := nongrowing_balance r L (i-1) hr (by omega) hRNG
  rw [hStep] at hDP hUP hRP hDU hUR hRQ
  rw [hDUP] at hDU
  rw [hURP] at hUR
  rw [hRQP] at hRQ
  obtain ⟨hDLow,hULow,hRLow⟩ := hPreviousLow
  have hDLowCurrent : carry d i=1 := by omega
  have hDBackPrevious : backCarry d L (i-1)=1 := by omega
  have hDBackCurrent : backCarry d L i=0 := by omega
  have hUPrevious : u (i-1)=2 := by omega
  have hULowCurrent : carry u i=0 := by omega
  have hUBackPrevious : backCarry u L (i-1)=0 := by omega
  have hRPrevious : r (i-1)=4 := by omega
  have hRLowCurrent : carry r i=0 := by omega
  have hRBackPrevious : backCarry r L (i-1)=0 := by omega
  have hRBackCurrent : backCarry r L i=1 := by omega
  have hQPrevious : q (i-1)=10 := by omega
  exact ⟨hUPrevious,hRPrevious,hQPrevious,hDLowCurrent,hULowCurrent,
    hRLowCurrent,hDBackPrevious,hDBackCurrent,hUBackPrevious,hRBackPrevious⟩

theorem seventeen_ten_nine_lower_profile
    (q s : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hs : Admissible (L+1) s)
    (hRoom : 2≤i ∧ i<L) (hQG : carry q L=1)
    (hMap : nextColumns q L (i-1)=s (i-1))
    (hQBefore : q (i-2)=17) (hQPrevious : q (i-1)=10)
    (hSBefore : s (i-2)=11) (hSCurrent : s i=9) :
    s (i-1)=9 ∧ carry s (i-1)=1 ∧ carry s i=1 ∧ carry s (i+1)=1 := by
  have hStep : i-1+1=i := by omega
  have hBeforeStep : i-2+1=i-1 := by omega
  have hPrevPrev : i-1-1=i-2 := by omega
  have hQB := column_constraints q L (i-2) hq (by omega)
  have hQP := column_constraints q L (i-1) hq (by omega)
  have hSB := column_constraints s (L+1) (i-2) hs (by omega)
  have hSP := column_constraints s (L+1) (i-1) hs (by omega)
  have hSC := column_constraints s (L+1) i hs (by omega)
  have hGrow := growing_balance q L (i-1) hq (by omega) (by omega) hQG
  rw [hBeforeStep] at hQB hSB
  rw [hStep] at hQP hSP
  rw [hStep,hPrevPrev,hMap] at hGrow
  have hQLowPrevious : carry q (i-1)=1 := by omega
  have hQLowCurrent : carry q i=1 := by omega
  have hQBackBefore : backCarry q L (i-2)=1 := by omega
  have hQBackPrevious : backCarry q L (i-1)=1 := by omega
  have hSPrevious : s (i-1)=9 := by omega
  have hSLowPrevious : carry s (i-1)=1 := by omega
  have hSLowCurrent : carry s i=1 := by omega
  have hSLowNext : carry s (i+1)=1 := by omega
  exact ⟨hSPrevious,hSLowPrevious,hSLowCurrent,hSLowNext⟩

end Direct196Nongrowth.ElevenFourPreviousTenLower
