import P196Research82.BWideCThreeNongrowingBitClassification

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

example
    (t K o k h p : Nat) (z v : Nat → Nat)
    (ht : 110≤t) (hK : 28≤K)
    (hz : Canonical (orbit 196 (t-6)) z K)
    (hc : carry (columnSum z K) K=0)
    (ho : o≤1) (hk : k≤1) (hh : h≤1) (hp : p≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 6=
      [9,17,1+9*o,8+9*k,6+9*h,3+9*p]) :
    o=0 ∧ ((k=0 ∧ h=0) ∨ (h=1 ∧ p=k)) := by
  exact P196Research82.BWideCThreeNongrowingBitClassification.late_supplied_nongrowing_fourteen_bit_alternatives t K o k h p z v ht hK hz hc ho hk hh hp hcols hprefix

#print axioms P196Research82.BWideCThreeNongrowingBitClassification.late_supplied_nongrowing_fourteen_bit_alternatives

example
    (t K o k h p : Nat) (z v : Nat → Nat)
    (ht : 110≤t) (hK : 28≤K)
    (hz : Canonical (orbit 196 (t-6)) z K)
    (hc : carry (columnSum z K) K=0)
    (ho : o≤1) (hk : k≤1) (hh : h≤1) (hp : p≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 6=
      [9,17,1+9*o,8+9*k,6+9*h,3+9*p])
    (hne : o=1 ∨ k=1 ∨ h=1) :
    o=0 ∧ h=1 ∧ p=k ∧
    wordPrefix (columnSum v K) 6=[9,17,1,8+9*k,15,3+9*k] := by
  exact P196Research82.BWideCThreeNongrowingBitClassification.late_supplied_nongrowing_first_terminal_bits t K o k h p z v ht hK hz hc ho hk hh hp hcols hprefix hne

#print axioms P196Research82.BWideCThreeNongrowingBitClassification.late_supplied_nongrowing_first_terminal_bits

example
    (t K o k h p : Nat) (z v : Nat → Nat)
    (ht : 110≤t) (hK : 28≤K)
    (hz : Canonical (orbit 196 (t-6)) z K)
    (hc : carry (columnSum z K) K=0)
    (ho : o≤1) (hk : k≤1) (hh : h≤1) (hp : p≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 6=
      [9,17,1+9*o,8+9*k,6+9*h,3+9*p])
    (hne : o=1 ∨ k=1 ∨ h=1) :
    wordPrefix (columnSum v K) 6=[9,17,1,8,15,3] ∨
    wordPrefix (columnSum v K) 6=[9,17,1,17,15,12] := by
  exact P196Research82.BWideCThreeNongrowingBitClassification.late_supplied_nongrowing_first_terminal_two_prefixes t K o k h p z v ht hK hz hc ho hk hh hp hcols hprefix hne

#print axioms P196Research82.BWideCThreeNongrowingBitClassification.late_supplied_nongrowing_first_terminal_two_prefixes

