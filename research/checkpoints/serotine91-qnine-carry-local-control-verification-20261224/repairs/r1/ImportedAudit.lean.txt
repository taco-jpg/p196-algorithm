import P196.Direct196Nongrowth.QNineCarryLocalControl
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hi : i<L) (hz : carry q L=0) (h9 : nextColumns q L i=9) :
    (q i=4 ∧ carry q i+carry q (L-(i+1))=1 ∧
      carry q (i+1)=0 ∧ carry q (L-i)=0) ∨
    (q i=9 ∧ carry q i+carry q (L-(i+1))=1 ∧
      carry q (i+1)=carry q i ∧ carry q (L-i)=carry q (L-(i+1))) ∨
    (q i=14 ∧ carry q i+carry q (L-(i+1))=1 ∧
      carry q (i+1)=1 ∧ carry q (L-i)=1) := by
  exact P196.Direct196Nongrowth.QNineCarryLocalControl.nongrowth_nine_carry_profile q L i hq hi hz h9

example :
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 12 4 9 9 0 1 1 0 0 1 1 0 0 0 0 1 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 3 7 14 9 1 0 0 0 0 1 0 0 0 0 1 1 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 3 7 14 9 0 0 0 0 1 1 0 1 0 0 1 0 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 12 4 9 9 0 1 0 0 1 0 1 0 0 1 1 0 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 6 14 9 9 1 0 0 1 1 0 0 1 1 1 1 0 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 17 14 9 9 0 1 1 1 1 0 1 0 1 0 1 0 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 0 1 4 9 1 0 1 0 1 0 0 0 0 1 0 0 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 6 12 5 10 0 0 0 1 0 0 0 0 1 1 0 0 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 6 12 5 10 0 0 1 1 0 0 0 0 1 0 0 0 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 0 1 4 9 0 0 1 0 0 0 0 1 0 1 0 1 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 17 14 9 9 0 1 0 1 0 1 1 0 1 1 0 1 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 6 14 9 9 1 0 1 1 0 1 0 1 1 0 0 1 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 12 4 9 9 0 1 1 0 0 1 1 0 0 0 0 1 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 3 7 14 9 1 0 0 0 0 1 0 0 0 0 1 1 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 3 7 14 9 0 0 0 0 1 1 0 1 0 0 1 0 ∧
    P196.Direct196Nongrowth.QNineCarryLocalControl.TripleCell 12 4 9 9 0 1 0 0 1 0 1 0 0 1 1 0 := by
  exact P196.Direct196Nongrowth.QNineCarryLocalControl.fixed_local_symmetric_control

example
    (e : Nat → Nat) (E : Nat) (he : Admissible E e)
    (hroom : 17≤E) (hg : carry e E=1)
    (he13 : e 13=8) (hLow14 : carry e 14=0)
    (hBack13 : carry e (E-13)=0) (he14 : e 14≤13)
    (hU14 : nextColumns e E 14=12)
    (hU15 : nextColumns e E 15=3)
    (hU16 : nextColumns e E 16=3) : False := by
  exact P196.Direct196Nongrowth.QNineCarryLocalControl.same_growth_predecessor_excludes_12_3_3 e E he hroom hg he13 hLow14 hBack13 he14 hU14 hU15 hU16

#print axioms P196.Direct196Nongrowth.QNineCarryLocalControl.nongrowth_nine_carry_profile
#print axioms P196.Direct196Nongrowth.QNineCarryLocalControl.fixed_local_symmetric_control
#print axioms P196.Direct196Nongrowth.QNineCarryLocalControl.same_growth_predecessor_excludes_12_3_3
