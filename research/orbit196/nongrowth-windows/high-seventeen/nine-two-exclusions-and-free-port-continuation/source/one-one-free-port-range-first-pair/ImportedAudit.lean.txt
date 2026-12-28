import P196.Direct196Nongrowth.NongrowingOneOneFutureRange
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

theorem audit_nongrowing_one_one_zero_reflected_range
    (d u r : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u) (hr : Admissible L r)
    (hi : i<L)
    (hNG : carry d L=0 ∧ carry u L=0)
    (hMaps : nextColumns d L i=u i ∧ nextColumns u L i=r i)
    (hLow : carry d i=1 ∧ carry u i=1 ∧ carry r i=0)
    (hBack : backCarry d L i=0 ∧ backCarry u L i=1 ∧ backCarry r L i=0) :
    9≤u i ∧ u i≤14 ∧ r i≤9 ∧
    carry u (i+1)=1 ∧ carry r (i+1)=0 ∧
    r i+20=2*u i+1+backCarry u L (i+1) ∧
    ((d i=4 ∧ carry d (i+1)=0 ∧ u i=9+backCarry d L (i+1) ∧
        r i+1=2*backCarry d L (i+1)+backCarry u L (i+1)) ∨
     (d i=5 ∧ carry d (i+1)=0 ∧ u i=11+backCarry d L (i+1) ∧
        r i=3+2*backCarry d L (i+1)+backCarry u L (i+1)) ∨
     (d i=6 ∧ carry d (i+1)=0 ∧ u i=13+backCarry d L (i+1) ∧
        r i=7+2*backCarry d L (i+1)+backCarry u L (i+1)) ∨
     (d i=9 ∧ carry d (i+1)=1 ∧ backCarry d L (i+1)=0 ∧
        u i=9 ∧ r i=0 ∧ backCarry u L (i+1)=1)) := by
  exact P196.Direct196Nongrowth.NongrowingOneOneFutureRange.nongrowing_one_one_zero_reflected_range d u r L i hd hu hr hi hNG hMaps hLow hBack

#print axioms P196.Direct196Nongrowth.NongrowingOneOneFutureRange.nongrowing_one_one_zero_reflected_range
