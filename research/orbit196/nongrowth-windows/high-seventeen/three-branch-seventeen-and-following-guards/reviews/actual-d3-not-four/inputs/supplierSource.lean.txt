import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Fixed D eleven/three/eighteen and previous lower D/U/R zero/zero/one force current S seven. A separate actual growing map sends previous Q ten after a coefficient at least seventeen to previous S at least nine. No guard is assumed, and S seven is not itself declared impossible. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.ElevenThreeEighteenFuture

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

theorem eleven_three_eighteen_forces_seven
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
    (hD : d (i-1)=11 ∧ d i=3 ∧ d (i+1)=18)
    (hPreviousLow : carry d (i-1)=0 ∧ carry u (i-1)=0 ∧ carry r (i-1)=1) :
    u (i-1)=2 ∧ u i=8 ∧ 16≤u (i+1) ∧ u (i+1)≤17 ∧
    r (i-1)=4 ∧ r i=17 ∧ 12≤r (i+1) ∧ r (i+1)≤15 ∧
    q (i-1)=10 ∧ q i=15 ∧ s i=7 := by
  obtain ⟨hD11,hD3,hDNext18⟩ := hD
  obtain ⟨hDLP,hULP,hRLP⟩ := hPreviousLow
  have hi : i<L := by omega
  have hiP : i-1<L := by omega
  have hIndex : i-1+1=i := by omega
  have hDP := large_column_ports d L (i-1) hd hiP (by omega)
  have hDC := small_column_ports d L i hd hi (by omega)
  have hDN := large_column_ports d L (i+1) hd hRoom.2 (by omega)
  have hDL : carry d i=1 := by simpa only [hIndex] using hDP.1
  have eDP := nongrowing_balance d L (i-1) hd hiP hDNG
  rw [hDUP,hIndex,hD11,hDLP,hDL,hDP.2,hDC.2] at eDP
  have hUP : u (i-1)=2 := by omega
  have eDC := nongrowing_balance d L i hd hi hDNG
  rw [hDU,hD3,hDL,hDC.1,hDC.2,hDN.2] at eDC
  have hUC : u i=8 := by omega
  have eDN := nongrowing_balance d L (i+1) hd hRoom.2 hDNG
  rw [hDUN,hDNext18,hDC.1,hDN.1,hDN.2] at eDN
  have hUNEq : u (i+1)=16+backCarry d L (i+2) := by omega
  have hDNextBack := back_bit d L (i+2) hd
  have hUNLo : 16≤u (i+1) := by omega
  have hUNHi : u (i+1)≤17 := by omega
  have hUPorts := small_column_ports u L (i-1) hu hiP (by omega)
  have hUCPorts := small_column_ports u L i hu hi (by omega)
  have hUNPorts := large_column_ports u L (i+1) hu hRoom.2 (by omega)
  have hUL : carry u i=0 := by simpa only [hIndex] using hUPorts.1
  have eUP := nongrowing_balance u L (i-1) hu hiP hUNG
  rw [hURP,hIndex,hUP,hULP,hUL,hUPorts.2,hUCPorts.2] at eUP
  have hRP : r (i-1)=4 := by omega
  have eUC := nongrowing_balance u L i hu hi hUNG
  rw [hUR,hUC,hUL,hUCPorts.1,hUCPorts.2,hUNPorts.2] at eUC
  have hRC : r i=17 := by omega
  have eUN := nongrowing_balance u L (i+1) hu hRoom.2 hUNG
  rw [hURN,hUCPorts.1,hUNPorts.1,hUNPorts.2] at eUN
  have hUNextBack := back_bit u L (i+2) hu
  have hRNLo : 12≤r (i+1) := by omega
  have hRNHi : r (i+1)≤15 := by omega
  have hRPorts := small_column_ports r L (i-1) hr hiP (by omega)
  have hRCPorts := large_column_ports r L i hr hi (by omega)
  have hRNPorts := large_column_ports r L (i+1) hr hRoom.2 (by omega)
  have hRL : carry r i=0 := by simpa only [hIndex] using hRPorts.1
  have eRP := nongrowing_balance r L (i-1) hr hiP hRNG
  rw [hRQP,hIndex,hRP,hRLP,hRL,hRPorts.2,hRCPorts.2] at eRP
  have hQP : q (i-1)=10 := by omega
  have eRC := nongrowing_balance r L i hr hi hRNG
  rw [hRQ,hRC,hRL,hRCPorts.1,hRCPorts.2,hRNPorts.2] at eRC
  have hQC : q i=15 := by omega
  have hQPorts := large_column_ports q L (i-1) hq hiP (by omega)
  have hQCPorts := large_column_ports q L i hq hi (by omega)
  have hQL : carry q i=1 := by simpa only [hIndex] using hQPorts.1
  have eQ := growing_balance q L i hq hRoom.1 hi hQG
  rw [hQS,hQC,hQP,hQL,hQCPorts.1,hQCPorts.2,hQPorts.2] at eQ
  have hS : s i=7 := by omega
  exact ⟨hUP,hUC,hUNLo,hUNHi,hRP,hRC,hRNLo,hRNHi,hQP,hQC,hS⟩


theorem ten_after_large_growing_previous_ge_nine
    (q s : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hRoom : 2≤i ∧ i<L) (hGrow : carry q L=1)
    (hMapPrev : nextColumns q L (i-1)=s (i-1))
    (hTen : q (i-1)=10) (hLarge : 17≤q (i-2)) :
    9≤s (i-1) := by
  have hiP : i-1<L := by omega
  have hiPP : i-2<L := by omega
  have hIndex : i-1+1=i := by omega
  have hIndex2 : i-2+1=i-1 := by omega
  have hSub : i-1-1=i-2 := by omega
  have hOlder := large_column_ports q L (i-2) hq hiPP (by omega)
  have hPrev := large_column_ports q L (i-1) hq hiP (by omega)
  have hLowPrev : carry q (i-1)=1 := by simpa only [hIndex2] using hOlder.1
  have hLow : carry q i=1 := by simpa only [hIndex] using hPrev.1
  have ePrev := growing_balance q L (i-1) hq (by omega) hiP hGrow
  rw [hMapPrev,hIndex,hSub,hTen,hLow,hOlder.2,hLowPrev,hPrev.2] at ePrev
  omega

#print axioms eleven_three_eighteen_forces_seven
#print axioms ten_after_large_growing_previous_ge_nine
end P196.Direct196Nongrowth.ElevenThreeEighteenFuture
