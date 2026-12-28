import P196.Direct196Nongrowth.ElevenThreeFreePorts
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_eleven_three_free_port_profile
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
    carry q i=1 ∧ carry q (i+1)=1 ∧ backCarry q L i=1  := by
  exact P196.Direct196Nongrowth.ElevenThreeFreePorts.eleven_three_free_port_profile d u r q s L i hd hu hr hq hi0 hi hDNG hUNG hRNG hQGrow hDUPrev hDU hURPrev hUR hRQPrev hRQ hQS hDPrev hDCurrent hDNextBack hDLowPrev hULowPrev hRLowPrev

#print axioms P196.Direct196Nongrowth.ElevenThreeFreePorts.eleven_three_free_port_profile
