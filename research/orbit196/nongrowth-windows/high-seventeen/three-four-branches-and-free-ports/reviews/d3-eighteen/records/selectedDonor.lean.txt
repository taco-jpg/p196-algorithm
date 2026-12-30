import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Three consecutive D coefficients eleven/five/five with previous lower D/U/R zero/zero/one force the SAME growing S coefficient eight. All intermediate coefficients and carries are derived from actual local maps. There is no guard premise or fixed free reflected-after bit. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.ElevenFiveFiveFuture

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

private theorem small_column_ports
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i<L) (hSmall : q i≤8) :
    carry q (i+1)=0 ∧ backCarry q L i=0 := by
  have h := column_constraints q L i hq hi
  omega

private theorem large_column_ports
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i<L) (hLarge : 10≤q i) :
    carry q (i+1)=1 ∧ backCarry q L i=1 := by
  have h := column_constraints q L i hq hi
  omega

theorem eleven_five_five_forces_eight
    (d u r q s : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u)
    (hr : Admissible L r) (hq : Admissible L q)
    (hRoom : 0<i ∧ i+1<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hRNG : carry r L=0) (hQG : carry q L=1)
    (hDUP : nextColumns d L (i-1)=u (i-1))
    (hDU : nextColumns d L i=u i)
    (hDUN : nextColumns d L (i+1)=u (i+1))
    (hURP : nextColumns u L (i-1)=r (i-1))
    (hUR : nextColumns u L i=r i)
    (hURN : nextColumns u L (i+1)=r (i+1))
    (hRQP : nextColumns r L (i-1)=q (i-1))
    (hRQ : nextColumns r L i=q i)
    (hQS : nextColumns q L i=s i)
    (hD : d (i-1)=11 ∧ d i=5 ∧ d (i+1)=5)
    (hPreviousLow : carry d (i-1)=0 ∧ carry u (i-1)=0 ∧ carry r (i-1)=1) :
    u (i-1)=2 ∧ u i=11 ∧ 10≤u (i+1) ∧ u (i+1)≤11 ∧
    r (i-1)=5 ∧ r i=3 ∧ r (i+1)≤4 ∧
    q (i-1)=11 ∧ q i=6 ∧ s i=8 := by
  obtain ⟨hD11,hD5,hDNext5⟩ := hD
  obtain ⟨hDLP,hULP,hRLP⟩ := hPreviousLow
  have hi : i<L := by omega
  have hiP : i-1<L := by omega
  have hIndex : i-1+1=i := by omega
  have hDP := large_column_ports d L (i-1) hd hiP (by omega)
  have hDC := small_column_ports d L i hd hi (by omega)
  have hDN := small_column_ports d L (i+1) hd hRoom.2 (by omega)
  have hDL : carry d i=1 := by simpa only [hIndex] using hDP.1
  have eDP := nongrowing_balance d L (i-1) hd hiP hDNG
  rw [hDUP,hIndex,hD11,hDLP,hDL,hDP.2,hDC.2] at eDP
  have hUP : u (i-1)=2 := by omega
  have eDC := nongrowing_balance d L i hd hi hDNG
  rw [hDU,hD5,hDL,hDC.1,hDC.2,hDN.2] at eDC
  have hUC : u i=11 := by omega
  have eDN := nongrowing_balance d L (i+1) hd hRoom.2 hDNG
  rw [hDUN,hDNext5,hDC.1,hDN.1,hDN.2] at eDN
  change u (i+1)=10+backCarry d L (i+2) at eDN
  have hDNextBack := back_bit d L (i+2) hd
  have hUNLo : 10≤u (i+1) := by omega
  have hUNHi : u (i+1)≤11 := by omega
  have hUPorts := small_column_ports u L (i-1) hu hiP (by omega)
  have hUCPorts := large_column_ports u L i hu hi (by omega)
  have hUNPorts := large_column_ports u L (i+1) hu hRoom.2 hUNLo
  have hUL : carry u i=0 := by simpa only [hIndex] using hUPorts.1
  have eUP := nongrowing_balance u L (i-1) hu hiP hUNG
  rw [hURP,hIndex,hUP,hULP,hUL,hUPorts.2,hUCPorts.2] at eUP
  have hRP : r (i-1)=5 := by omega
  have eUC := nongrowing_balance u L i hu hi hUNG
  rw [hUR,hUC,hUL,hUCPorts.1,hUCPorts.2,hUNPorts.2] at eUC
  have hRC : r i=3 := by omega
  have eUN := nongrowing_balance u L (i+1) hu hRoom.2 hUNG
  rw [hURN,hUCPorts.1,hUNPorts.1,hUNPorts.2] at eUN
  have hUNextBack := back_bit u L (i+2) hu
  have hRNHi : r (i+1)≤4 := by omega
  have hRPorts := small_column_ports r L (i-1) hr hiP (by omega)
  have hRCPorts := small_column_ports r L i hr hi (by omega)
  have hRNPorts := small_column_ports r L (i+1) hr hRoom.2 (by omega)
  have hRL : carry r i=0 := by simpa only [hIndex] using hRPorts.1
  have eRP := nongrowing_balance r L (i-1) hr hiP hRNG
  rw [hRQP,hIndex,hRP,hRLP,hRL,hRPorts.2,hRCPorts.2] at eRP
  have hQP : q (i-1)=11 := by omega
  have eRC := nongrowing_balance r L i hr hi hRNG
  rw [hRQ,hRC,hRL,hRCPorts.1,hRCPorts.2,hRNPorts.2] at eRC
  have hQC : q i=6 := by omega
  have hQPorts := large_column_ports q L (i-1) hq hiP (by omega)
  have hQCPorts := small_column_ports q L i hq hi (by omega)
  have hQL : carry q i=1 := by simpa only [hIndex] using hQPorts.1
  have eQ := growing_balance q L i hq hRoom.1 hi hQG
  rw [hQS,hQC,hQP,hQL,hQCPorts.1,hQCPorts.2,hQPorts.2] at eQ
  have hS : s i=8 := by omega
  exact ⟨hUP,hUC,hUNLo,hUNHi,hRP,hRC,hRNHi,hQP,hQC,hS⟩

#print axioms eleven_five_five_forces_eight
end P196.Direct196Nongrowth.ElevenFiveFiveFuture
