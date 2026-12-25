import P196.Direct196Nongrowth.FourteenAncestorNongrowthChains

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 9 ∧ (nextColumns q L) 1 = 16 ∧ (nextColumns q L) 2 = 2 ∧ (nextColumns q L) 3 = (3+9*r))) :
    7 ≤ L ∧ carry q L = 0 ∧
      (4 ≤ L ∧ q 0 = 4 ∧ q 1 = 18 ∧ q 2 = 0 ∧ q 3 = (11+5*r)) ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧
      carry q 3 = 0 ∧ carry q 4 = 1 ∧
      carry q (L-1) = 1 ∧ carry q (L-2) = 0 ∧
      carry q (L-3) = 1 ∧ carry q (L-4) = (1-r) :=
  P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.prefix_9162_inverse q L r hr ha hp

example (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hz : carry q L = 0)
    (hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 9 ∧ (nextColumns q L) 1 = 16 ∧ (nextColumns q L) 2 = 11 ∧ (nextColumns q L) 3 = (3+9*r))) :
    7 ≤ L ∧ carry q L = 0 ∧
      (4 ≤ L ∧ q 0 = 4 ∧ q 1 = 18 ∧ q 2 = 5 ∧ q 3 = (1+5*r)) ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧
      carry q 3 = 0 ∧ carry q 4 = 0 ∧
      carry q (L-1) = 1 ∧ carry q (L-2) = 0 ∧
      carry q (L-3) = 0 ∧ carry q (L-4) = (1-r) :=
  P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.nongrowing_91611_inverse q L r hr ha hz hp

example (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 4 ∧ (nextColumns q L) 1 = 18 ∧ (nextColumns q L) 2 = 0 ∧ (nextColumns q L) 3 = (11+5*r))) :
    7 ≤ L ∧ carry q L = 0 ∧
      (4 ≤ L ∧ q 0 = 2 ∧ q 1 = 9 ∧ q 2 = 0 ∧ q 3 = (5+3*r)) ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧
      carry q 3 = 0 ∧ carry q 4 = 0 ∧
      carry q (L-1) = 0 ∧ carry q (L-2) = 0 ∧
      carry q (L-3) = 0 ∧ carry q (L-4) = (1-r) :=
  P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.prefix_4180_inverse q L r hr ha hp

example (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 4 ∧ (nextColumns q L) 1 = 18 ∧ (nextColumns q L) 2 = 5 ∧ (nextColumns q L) 3 = (1+5*r))) :
    7 ≤ L ∧ carry q L = 0 ∧
      (4 ≤ L ∧ q 0 = 2 ∧ q 1 = 9 ∧ q 2 = 2 ∧ q 3 = (10+3*r)) ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧
      carry q 3 = 0 ∧ carry q 4 = 1 ∧
      carry q (L-1) = 0 ∧ carry q (L-2) = 0 ∧
      carry q (L-3) = 1 ∧ carry q (L-4) = (1-r) :=
  P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.prefix_4185_inverse q L r hr ha hp

example (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 2 ∧ (nextColumns q L) 1 = 9 ∧ (nextColumns q L) 2 = 0 ∧ (nextColumns q L) 3 = (5+3*r))) :
    7 ≤ L ∧ carry q L = 0 ∧
      (4 ≤ L ∧ q 0 = 1 ∧ q 1 = 4 ∧ q 2 = 10 ∧ q 3 = (2+r)) ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧
      carry q 3 = 1 ∧ carry q 4 = 0 ∧
      carry q (L-1) = 0 ∧ carry q (L-2) = 1 ∧
      carry q (L-3) = 0 ∧ carry q (L-4) = (r) :=
  P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.prefix_290_inverse q L r hr ha hp

example (q : Nat → Nat) (L r : Nat)
    (hr : r ≤ 1) (ha : Admissible L q)
    (hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 2 ∧ (nextColumns q L) 1 = 9 ∧ (nextColumns q L) 2 = 2 ∧ (nextColumns q L) 3 = (10+3*r))) :
    7 ≤ L ∧ carry q L = 0 ∧
      (4 ≤ L ∧ q 0 = 1 ∧ q 1 = 4 ∧ q 2 = 11 ∧ q 3 = (4+2*r)) ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧
      carry q 3 = 1 ∧ carry q 4 = 0 ∧
      carry q (L-1) = 0 ∧ carry q (L-2) = 1 ∧
      carry q (L-3) = 0 ∧ carry q (L-4) = (1-r) :=
  P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.prefix_292_inverse q L r hr ha hp

example
    (a b c d : Nat) (R : (Nat → Nat) → Nat → Prop)
    (hraw : ∀ (q : Nat → Nat) (W : Nat), Admissible W q →
      (4 ≤ nextWidth q W ∧ (nextColumns q W) 0 = a ∧
        (nextColumns q W) 1 = b ∧ (nextColumns q W) 2 = c ∧
        (nextColumns q W) 3 = d) → R q W)
    (n : Nat) (e f : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hf : Canonical (step n) f L)
    (hp : (4 ≤ L ∧ (columnSum f L) 0 = a ∧
      (columnSum f L) 1 = b ∧ (columnSum f L) 2 = c ∧
      (columnSum f L) 3 = d)) :
    nextWidth (columnSum e W) W = L ∧ R (columnSum e W) W :=
  P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.numeric_pullback a b c d R hraw n e f W L he hf hp

#print axioms P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.prefix_9162_inverse
#print axioms P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.nongrowing_91611_inverse
#print axioms P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.prefix_4180_inverse
#print axioms P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.prefix_4185_inverse
#print axioms P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.prefix_290_inverse
#print axioms P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.prefix_292_inverse
#print axioms P196.Direct196Nongrowth.FourteenAncestorNongrowthChains.numeric_pullback
