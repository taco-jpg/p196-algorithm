import P196.Direct196Nongrowth.ElevenLowFifthCoupling

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false

example
    (k j c b : Nat → Nat) (K : Nat)
    (hk : Admissible K k) (hj : Admissible K j)
    (hc : Admissible (K+1) c) (hK : 6 ≤ K)
    (hk0 : carry k K = 0) (hj1 : carry j K = 1)
    (hc0 : carry c (K+1) = 0)
    (hkj : ∀ i, i < K → nextColumns k K i = j i)
    (hjc : ∀ i, i < K+1 → nextColumns j K i = c i)
    (hcb : ∀ i, i < K+1 → nextColumns c (K+1) i = b i)
    (hkp : wordPrefix k 5 = [6,13,13,10,14])
    (hjp : wordPrefix j 5 = [13,7,8,2,9])
    (hcp : wordPrefix c 5 = [4,11,15,10,11]) :
    1 ≤ j 5 ∧ 10 ≤ c 5 ∧ b 4 = 4 :=
  P196.Direct196Nongrowth.ElevenLowFifthCoupling.physical_three_step_forced_fifth k j c b K hk hj hc hK hk0 hj1 hc0 hkj hjc hcb hkp hjp hcp

example
    (t : Nat) (c b f a e d : Nat → Nat) (C B U V W L r : Nat)
    (hc : Canonical (orbit 196 (t-5)) c C)
    (hb : Canonical (orbit 196 (t-4)) b B)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    (columnSum f U 1 = 7 →
      6 ≤ r ∧ columnSum b B 4 = 4 ∧ 10 ≤ columnSum c C 5) ∧
    (r = 5 → columnSum f U 1 = 16 ∧ columnSum f U 2 = 13) :=
  P196.Direct196Nongrowth.ElevenLowFifthCoupling.actual196_low_fifth_coupling t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent

#print axioms P196.Direct196Nongrowth.ElevenLowFifthCoupling.physical_three_step_forced_fifth
#print axioms P196.Direct196Nongrowth.ElevenLowFifthCoupling.actual196_low_fifth_coupling
