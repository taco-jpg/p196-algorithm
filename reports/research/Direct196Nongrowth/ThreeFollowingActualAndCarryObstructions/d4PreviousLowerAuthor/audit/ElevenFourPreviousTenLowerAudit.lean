import P196.Direct196Nongrowth.ElevenFourPreviousTenLower

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap

open Direct196Nongrowth.ElevenFourPreviousTenLower

example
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
  exact eleven_four_previous_ten_profile d u r q L i hd hu hr hRoom hDNG hUNG hRNG hDUP hURP hRQP hDPrevious hDCurrent hPreviousLow hUBack hRCurrent

#print axioms Direct196Nongrowth.ElevenFourPreviousTenLower.eleven_four_previous_ten_profile

example
    (q s : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hs : Admissible (L+1) s)
    (hRoom : 2≤i ∧ i<L) (hQG : carry q L=1)
    (hMap : nextColumns q L (i-1)=s (i-1))
    (hQBefore : q (i-2)=17) (hQPrevious : q (i-1)=10)
    (hSBefore : s (i-2)=11) (hSCurrent : s i=9) :
    s (i-1)=9 ∧ carry s (i-1)=1 ∧ carry s i=1 ∧ carry s (i+1)=1 := by
  exact seventeen_ten_nine_lower_profile q s L i hq hs hRoom hQG hMap hQBefore hQPrevious hSBefore hSCurrent

#print axioms Direct196Nongrowth.ElevenFourPreviousTenLower.seventeen_ten_nine_lower_profile
