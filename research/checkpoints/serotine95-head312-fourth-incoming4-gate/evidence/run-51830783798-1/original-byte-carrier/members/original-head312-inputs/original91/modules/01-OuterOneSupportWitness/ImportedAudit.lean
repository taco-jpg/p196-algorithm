import P196.Direct196Nongrowth.OuterOneSupportWitness
open P196.Direct196Nongrowth.OuterOneSupport
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false

example : ∀ (x c u : Nat)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_hu : u < 10),
    witnessY x c u ≤ 18 ∧
    (witnessY x c u + (x + 1) / 10) % 10 = u ∧
    (witnessY x c u + c) / 10 = c :=
  P196.Direct196Nongrowth.OuterOneSupport.witness_y_properties

example : ∀ (x c u : Nat)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_hu : u < 10),
    Admissible 7 (witnessColumns x c u) :=
  P196.Direct196Nongrowth.OuterOneSupport.witness_admissible

example : ∀ (x c u : Nat)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_hu : u < 10),
    carry (witnessColumns x c u) 1 = 1 ∧
    carry (witnessColumns x c u) 2 = (x + 1) / 10 ∧
    carry (witnessColumns x c u) 4 = c ∧
    carry (witnessColumns x c u) 5 = c ∧
    carry (witnessColumns x c u) 6 = (x + c) / 10 ∧
    carry (witnessColumns x c u) 7 = 1 :=
  P196.Direct196Nongrowth.OuterOneSupport.witness_carries

example : ∀ (x c u : Nat)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_hu : u < 10),
    carry (witnessColumns x c u) 7 = 1 ∧
    nextWidth (witnessColumns x c u) 7 = 8 ∧
    nextColumns (witnessColumns x c u) 7 0 = 1 ∧
    nextColumns (witnessColumns x c u) 7 1 = scalarFirst x c ∧
    nextColumns (witnessColumns x c u) 7 2 = scalarSecond x c u :=
  P196.Direct196Nongrowth.OuterOneSupport.witness_successor

example : ∀ (x c u : Nat)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_hu : u < 10),
    ∃ n d e, 0 < n ∧ Canonical n d 7 ∧ Canonical (step n) e 8 ∧
      columnSum e 8 0 = 1 ∧ columnSum e 8 1 = scalarFirst x c ∧
      columnSum e 8 2 = scalarSecond x c u :=
  P196.Direct196Nongrowth.OuterOneSupport.scalar_numeric_witness

#print axioms P196.Direct196Nongrowth.OuterOneSupport.witness_y_properties
#print axioms P196.Direct196Nongrowth.OuterOneSupport.witness_admissible
#print axioms P196.Direct196Nongrowth.OuterOneSupport.witness_carries
#print axioms P196.Direct196Nongrowth.OuterOneSupport.witness_successor
#print axioms P196.Direct196Nongrowth.OuterOneSupport.scalar_numeric_witness
