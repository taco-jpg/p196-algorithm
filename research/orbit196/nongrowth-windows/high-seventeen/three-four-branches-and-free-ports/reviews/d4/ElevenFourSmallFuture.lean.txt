import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Fixed D eleven/four and next D at most four yield five exact actual-carry alternatives. The nonexceptional alternative has next D at least two. A separate growing-row lemma derives the current lower S carry from previous Q twelve after a coefficient at least seventeen. No guard or fixed free reflected-after port is assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.ElevenFourSmallFuture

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

theorem eleven_four_small_future_cases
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
    (hRQN : nextColumns r L (i+1)=q (i+1))
    (hQS : nextColumns q L i=s i)
    (hQSN : nextColumns q L (i+1)=s (i+1))
    (hD : d (i-1)=11 ∧ d i=4 ∧ d (i+1)≤4)
    (hPreviousLow : carry d (i-1)=0 ∧ carry u (i-1)=0 ∧ carry r (i-1)=1) :
    (2≤d (i+1) ∧ u i=9 ∧ r i=18 ∧ q i=17 ∧ s i=9 ∧
      backCarry u L i=0 ∧ backCarry u L (i+1)=0 ∧ backCarry r L (i+1)=1) ∨
    s i=8 ∨ (q (i-1)=12 ∧ s i=2) ∨ s i=3 ∨ s (i+1)=18 := by
  obtain ⟨hD11,hD4,hDNext⟩ := hD
  obtain ⟨hDLP,hULP,hRLP⟩ := hPreviousLow
  have hi : i<L := by omega
  have hiP : i-1<L := by omega
  have hIndex : i-1+1=i := by omega
  have hPred : i+1-1=i := by omega
  have hDP := large_column_ports d L (i-1) hd hiP (by omega)
  have hDC := small_column_ports d L i hd hi (by omega)
  have hDN := small_column_ports d L (i+1) hd hRoom.2 (by omega)
  have hDL : carry d i=1 := by simpa only [hIndex] using hDP.1
  have eDP := nongrowing_balance d L (i-1) hd hiP hDNG
  rw [hDUP,hIndex,hD11,hDLP,hDL,hDP.2,hDC.2] at eDP
  have hUP : u (i-1)=2 := by omega
  have eDC := nongrowing_balance d L i hd hi hDNG
  rw [hDU,hD4,hDL,hDC.1,hDC.2,hDN.2] at eDC
  have hUC : u i=9 := by omega
  have eDN := nongrowing_balance d L (i+1) hd hRoom.2 hDNG
  rw [hDUN,hDC.1,hDN.1,hDN.2] at eDN
  change u (i+1)=2*d (i+1)+backCarry d L (i+2) at eDN
  have hDAB := back_bit d L (i+2) hd
  have hUNHi : u (i+1)≤9 := by omega
  have hUPorts := small_column_ports u L (i-1) hu hiP (by omega)
  have hUCC := column_constraints u L i hu hi
  have hUNC := column_constraints u L (i+1) hu hRoom.2
  have hUL : carry u i=0 := by simpa only [hIndex] using hUPorts.1
  have hULN : carry u (i+1)=0 := by omega
  have hULA : carry u (i+2)=0 := by omega
  have eUP := nongrowing_balance u L (i-1) hu hiP hUNG
  rw [hURP,hIndex,hUP,hULP,hUL,hUPorts.2] at eUP
  change r (i-1)=4+backCarry u L i at eUP
  have hRPHi : r (i-1)≤5 := by omega
  have hRPorts := small_column_ports r L (i-1) hr hiP (by omega)
  have hRL : carry r i=0 := by simpa only [hIndex] using hRPorts.1
  have eUC := nongrowing_balance u L i hu hi hUNG
  rw [hUR,hUC,hUL,hULN] at eUC
  change r i+10*backCarry u L i=18+backCarry u L (i+1) at eUC
  have eUN := nongrowing_balance u L (i+1) hu hRoom.2 hUNG
  rw [hURN,hULN,hULA] at eUN
  change r (i+1)+10*backCarry u L (i+1)=
    2*u (i+1)+backCarry u L (i+2) at eUN
  have hRCC := column_constraints r L i hr hi
  have hRNC := column_constraints r L (i+1) hr hRoom.2
  by_cases hUB0 : backCarry u L i=0
  · have hUBN0 : backCarry u L (i+1)=0 := by omega
    have hRC : r i=18 := by omega
    have hRP : r (i-1)=4 := by omega
    have hRCPorts := large_column_ports r L i hr hi (by omega)
    have eRP := nongrowing_balance r L (i-1) hr hiP hRNG
    rw [hRQP,hIndex,hRP,hRLP,hRL,hRPorts.2,hRCPorts.2] at eRP
    have hQP : q (i-1)=10 := by omega
    have eRC := nongrowing_balance r L i hr hi hRNG
    rw [hRQ,hRC,hRL,hRCPorts.1,hRCPorts.2] at eRC
    have hQCLo : 16≤q i := by omega
    have hQPorts := large_column_ports q L (i-1) hq hiP (by omega)
    have hQCPorts := large_column_ports q L i hq hi (by omega)
    have hQL : carry q i=1 := by simpa only [hIndex] using hQPorts.1
    have eQ := growing_balance q L i hq hRoom.1 hi hQG
    rw [hQS,hQP,hQL,hQCPorts.1,hQCPorts.2,hQPorts.2] at eQ
    have hS : s i=8+backCarry r L (i+1) := by omega
    by_cases hRB0 : backCarry r L (i+1)=0
    · exact Or.inr (Or.inl (by omega))
    · have hRB1 : backCarry r L (i+1)=1 := by omega
      have hRNLo : 9≤r (i+1) := by omega
      have hUNLo : 4≤u (i+1) := by omega
      have hDLo : 2≤d (i+1) := by omega
      exact Or.inl ⟨hDLo,hUC,hRC,by omega,by omega,hUB0,hUBN0,hRB1⟩
  · have hUB1 : backCarry u L i=1 := by omega
    have hUBN1 : backCarry u L (i+1)=1 := by omega
    have hUN : u (i+1)=9 := by omega
    have hUBA1 : backCarry u L (i+2)=1 := by omega
    have hRP : r (i-1)=5 := by omega
    have hRC : r i=9 := by omega
    have hRN : r (i+1)=9 := by omega
    have hRLN : carry r (i+1)=0 := by omega
    have hRLA : carry r (i+2)=0 := by omega
    have hRBackEq : backCarry r L i=backCarry r L (i+1) := by omega
    have hRNextBackEq : backCarry r L (i+1)=backCarry r L (i+2) := by omega
    have eRP := nongrowing_balance r L (i-1) hr hiP hRNG
    rw [hRQP,hIndex,hRP,hRLP,hRL,hRPorts.2] at eRP
    have eRC := nongrowing_balance r L i hr hi hRNG
    rw [hRQ,hRC,hRL,hRLN] at eRC
    have eRN := nongrowing_balance r L (i+1) hr hRoom.2 hRNG
    rw [hRQN,hRN,hRLN,hRLA] at eRN
    by_cases hRB0 : backCarry r L i=0
    · have hQP : q (i-1)=11 := by omega
      have hQC : q i=18 := by omega
      have hQN : q (i+1)=18 := by omega
      have hQCPorts := large_column_ports q L i hq hi (by omega)
      have hQNPorts := large_column_ports q L (i+1) hq hRoom.2 (by omega)
      have eQN := growing_balance q L (i+1) hq (by omega) hRoom.2 hQG
      rw [hQSN,hPred,hQC,hQN,hQCPorts.1,hQNPorts.1,hQCPorts.2,hQNPorts.2] at eQN
      have hSNext : s (i+1)=18 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr hSNext)))
    · have hRB1 : backCarry r L i=1 := by omega
      have hQP : q (i-1)=12 := by omega
      have hQC : q i=9 := by omega
      have hQPorts := large_column_ports q L (i-1) hq hiP (by omega)
      have hQCC := column_constraints q L i hq hi
      have hQL : carry q i=1 := by simpa only [hIndex] using hQPorts.1
      have hQLN : carry q (i+1)=1 := by omega
      have eQ := growing_balance q L i hq hRoom.1 hi hQG
      rw [hQS,hQP,hQC,hQL,hQLN,hQPorts.2] at eQ
      have hS : s i=2+backCarry q L i := by omega
      by_cases hQB0 : backCarry q L i=0
      · exact Or.inr (Or.inr (Or.inl ⟨hQP,by omega⟩))
      · have hQB1 : backCarry q L i=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))

theorem twelve_after_large_growing_lower_one
    (q s : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hs : Admissible (L+1) s)
    (hRoom : 2≤i ∧ i<L) (hGrow : carry q L=1)
    (hMapPrev : nextColumns q L (i-1)=s (i-1))
    (hTwelve : q (i-1)=12) (hLarge : 17≤q (i-2)) :
    carry s i=1 := by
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
  rw [hMapPrev,hIndex,hSub,hTwelve,hLow,hOlder.2,hLowPrev,hPrev.2] at ePrev
  have hSPrev : 10≤s (i-1) := by omega
  have hSPorts := large_column_ports s (L+1) (i-1) hs (by omega) hSPrev
  simpa only [hIndex] using hSPorts.1

#print axioms eleven_four_small_future_cases
#print axioms twelve_after_large_growing_lower_one
end P196.Direct196Nongrowth.ElevenFourSmallFuture
