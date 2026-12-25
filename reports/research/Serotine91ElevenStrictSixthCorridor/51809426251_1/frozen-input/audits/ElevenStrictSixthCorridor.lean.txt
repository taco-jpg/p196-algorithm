import P196.Direct196Nongrowth.ElevenStrictSixthCorridor

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (q p : Nat → Nat) (V W r s : Nat)
    (hq : Admissible V q) (hp : Admissible W p)
    (hV : 6 ≤ V) (hW : 6 ≤ W) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hq4 : q 4 = r+7) (hg : carry q V = 1)
    (hp5 : p 5 = nextColumns q V 5)
    (hlow : carry p 5 = 0)
    (hs : s = output p 5 + (r-2) + carry p (W-5)) :
    r ≤ s+1 ∧ (s+1 = r → p 5 = 10) :=
  P196.Direct196Nongrowth.ElevenStrictSixthCorridor.physical_two_growth_strict_sixth_lower q p V W r s hq hp hV hW hr0 hr1 hq4 hg hp5 hlow hs

example
    (t : Nat) (f a e d : Nat → Nat) (U V W L r : Nat)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    r ≤ columnSum d L 5 + 1 ∧ columnSum d L 5 ≤ r+8 ∧
      (columnSum d L 5 + 1 = r → columnSum e W 5 = 10) :=
  P196.Direct196Nongrowth.ElevenStrictSixthCorridor.actual196_same_predecessors_strict_corridor t f a e d U V W L r hf ha he hd hL hr0 hr1 hcurrent

example
    (t : Nat) (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    r ≤ columnSum d L 5 + 1 ∧ columnSum d L 5 ≤ r+8 :=
  P196.Direct196Nongrowth.ElevenStrictSixthCorridor.actual196_strict_sixth_corridor t d L r hd hL hr0 hr1 hcurrent

#print axioms P196.Direct196Nongrowth.ElevenStrictSixthCorridor.physical_two_growth_strict_sixth_lower
#print axioms P196.Direct196Nongrowth.ElevenStrictSixthCorridor.actual196_same_predecessors_strict_corridor
#print axioms P196.Direct196Nongrowth.ElevenStrictSixthCorridor.actual196_strict_sixth_corridor
