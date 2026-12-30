import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. SAME D eleven/three profile after three nongrowing rows and one growing row. The next U and R reflected carry bits remain free. No next coefficient, guard, tail or extra admissibility premise is added. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ElevenThreeFreePorts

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

theorem eleven_three_free_port_profile
    (d u r q s : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u)
    (hr : Admissible L r) (hq : Admissible L q)
    (hi0 : 0<i) (hi : i<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hRNG : carry r L=0) (hQGrow : carry q L=1)
    (hDUPrev : nextColumns d L (i-1)=u (i-1))
    (hDU : nextColumns d L i=u i)
    (hURPrev : nextColumns u L (i-1)=r (i-1))
    (hUR : nextColumns u L i=r i)
    (hRQPrev : nextColumns r L (i-1)=q (i-1))
    (hRQ : nextColumns r L i=q i)
    (hQS : nextColumns q L i=s i)
    (hDPrev : d (i-1)=11) (hDCurrent : d i=3)
    (hDNextBack : backCarry d L (i+1)=1)
    (hDLowPrev : carry d (i-1)=0)
    (hULowPrev : carry u (i-1)=0)
    (hRLowPrev : carry r (i-1)=1) :
    u (i-1)=2 ∧ u i=8 ∧ r (i-1)=4 ∧
    r i=16+backCarry u L (i+1) ∧ q (i-1)=10 ∧
    q i=12+2*backCarry u L (i+1)+backCarry r L (i+1) ∧
    s i=4+2*backCarry u L (i+1)+backCarry r L (i+1) ∧
    4≤s i ∧ s i≤7 ∧
    backCarry u L (i+1)≤1 ∧ backCarry r L (i+1)≤1 ∧
    carry d i=1 ∧ carry d (i+1)=0 ∧ backCarry d L i=0 ∧
    carry u i=0 ∧ carry u (i+1)=0 ∧ backCarry u L i=0 ∧
    carry r i=0 ∧ carry r (i+1)=1 ∧ backCarry r L i=1 ∧
    carry q i=1 ∧ carry q (i+1)=1 ∧ backCarry q L i=1 := by
  have hPrev : i-1<L := by omega
  have hStep : i-1+1=i := by omega
  have hDP := column_constraints d L (i-1) hd hPrev
  have hDC := column_constraints d L i hd hi
  have hUP := column_constraints u L (i-1) hu hPrev
  have hUC := column_constraints u L i hu hi
  have hRP := column_constraints r L (i-1) hr hPrev
  have hRC := column_constraints r L i hr hi
  have hQP := column_constraints q L (i-1) hq hPrev
  have hQC := column_constraints q L i hq hi
  simp only [hStep] at hDP hUP hRP hQP
  have eDP := nongrowing_balance d L (i-1) hd hPrev hDNG
  have eDC := nongrowing_balance d L i hd hi hDNG
  have eUP := nongrowing_balance u L (i-1) hu hPrev hUNG
  have eUC := nongrowing_balance u L i hu hi hUNG
  have eRP := nongrowing_balance r L (i-1) hr hPrev hRNG
  have eRC := nongrowing_balance r L i hr hi hRNG
  have eQC := growing_balance q L i hq hi0 hi hQGrow
  rw [hDUPrev,hStep] at eDP
  rw [hDU] at eDC
  rw [hURPrev,hStep] at eUP
  rw [hUR] at eUC
  rw [hRQPrev,hStep] at eRP
  rw [hRQ] at eRC
  rw [hQS] at eQC
  have hDPorts :
      carry d i=1 ∧ carry d (i+1)=0 ∧
      backCarry d L i=0 ∧ backCarry d L (i-1)=1 := by
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  have hUPrev : u (i-1)=2 := by omega
  have hUCurrent : u i=8 := by omega
  have hUPorts :
      carry u i=0 ∧ carry u (i+1)=0 ∧
      backCarry u L i=0 ∧ backCarry u L (i-1)=0 := by
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  have hRPrev : r (i-1)=4 := by omega
  have hRCurrent : r i=16+backCarry u L (i+1) := by omega
  have hRPorts :
      carry r i=0 ∧ carry r (i+1)=1 ∧
      backCarry r L i=1 ∧ backCarry r L (i-1)=0 := by
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  have hQPrev : q (i-1)=10 := by omega
  have hQCurrent :
      q i=12+2*backCarry u L (i+1)+backCarry r L (i+1) := by omega
  have hQPorts :
      carry q i=1 ∧ carry q (i+1)=1 ∧
      backCarry q L i=1 ∧ backCarry q L (i-1)=1 := by
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  have hSCurrent :
      s i=4+2*backCarry u L (i+1)+backCarry r L (i+1) := by omega
  refine ⟨hUPrev,hUCurrent,hRPrev,hRCurrent,hQPrev,hQCurrent,hSCurrent,
    ?_,?_,hUC.2.2.2.2.1,hRC.2.2.2.2.1,
    hDPorts.1,hDPorts.2.1,hDPorts.2.2.1,
    hUPorts.1,hUPorts.2.1,hUPorts.2.2.1,
    hRPorts.1,hRPorts.2.1,hRPorts.2.2.1,
    hQPorts.1,hQPorts.2.1,hQPorts.2.2.1⟩ <;> omega

#print axioms P196.Direct196Nongrowth.ElevenThreeFreePorts.eleven_three_free_port_profile
end P196.Direct196Nongrowth.ElevenThreeFreePorts
