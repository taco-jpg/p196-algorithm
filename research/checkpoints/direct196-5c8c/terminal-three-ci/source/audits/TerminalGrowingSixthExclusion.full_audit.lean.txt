import P196.DigitCarry.TerminalGrowingSixthExclusion
open DecimalDigits Lychrel196 FoldedDecimal
open DecimalPrefixCylinderAncestry DecimalTerminalNineGrowingCylinders
open DecimalTerminalGrowingSixthExclusion

example (t k J : Nat) (e : Nat → Nat)
    (ht : k+10≤t) (he : Canonical (orbit 196 t) e J)
    (ps : List (List Nat)) (hp : cols (columnSum e J) 0 6∈ps) :
    ∃ d K, Canonical (orbit 196 (t-k)) d K ∧
      cols (columnSum d K) 0 6∈inverseLayersClosed ps k :=
  actual196_six_prefix_ancestry_closed t k J e ht he ps hp

example (t J : Nat) (e : Nat → Nat)
    (ht : 21≤t) (he : Canonical (orbit 196 t) e J) :
    cols (columnSum e J) 0 6 ∉ [[14,16,12,18,9,9],[14,16,12,18,9,10],[14,16,12,18,9,11],[14,16,12,18,9,12],[14,16,12,18,9,13],[14,16,12,18,9,14],[14,16,12,18,9,15],[14,16,12,18,9,16],[14,16,12,18,9,17],[14,16,12,18,9,18]] :=
  actual196_no_growing_sixth_late t J e ht he

#print axioms DecimalTerminalGrowingSixthExclusion.actual196_six_prefix_ancestry_closed
#print axioms DecimalTerminalGrowingSixthExclusion.actual196_no_growing_sixth_late
