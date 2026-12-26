import P196Research82.BWideCThreeNongrowingZeroOne

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196Research82.BWideCThreeNongrowingZeroOne
set_option autoImplicit false
set_option Elab.async false

example
    (a : Nat → Nat) (K eta : Nat) (ha : Admissible K a)
    (hK : 6≤K) (heta : eta≤1)
    (hp : wordPrefix (nextColumns a K) 5=[1,4,12,11,10+eta]) :
    7+eta≤nextColumns a K 5 := by
  exact incoming_one_four_twelve_eleven_lower_bound a K eta ha hK heta hp

#print axioms P196Research82.BWideCThreeNongrowingZeroOne.incoming_one_four_twelve_eleven_lower_bound

example
    (s K eta : Nat) (z v : Nat → Nat)
    (hs : 2≤s) (hK : 6≤K)
    (hz : Canonical (orbit 196 s) z K)
    (hc : carry (columnSum z K) K=0) (heta : eta≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hp : wordPrefix (columnSum v K) 5=[9,17,1,17,6+9*eta]) :
    wordPrefix (columnSum z K) 5=[4,18,10,8,3+4*eta] ∧
    wordPrefix (carry (columnSum z K)) 6=[0,0,1,1,0,0] ∧
    wordPrefix (fun i => carry (columnSum z K) (K-i)) 6=[0,1,1,0,0,eta] ∧
    ∃ y x : Nat → Nat,
      Canonical (orbit 196 (s-1)) y K ∧
      Canonical (orbit 196 (s-2)) x K ∧
      carry (columnSum y K) K=0 ∧ nextWidth (columnSum y K) K=K ∧
      wordPrefix (columnSum y K) 5=[2,9,5,4,1+2*eta] ∧
      wordPrefix (carry (columnSum y K)) 6=[0,0,0,0,0,0] ∧
      wordPrefix (fun i => carry (columnSum y K) (K-i)) 6=[0,0,0,0,0,1] ∧
      (∀ i, i<K → output (columnSum y K) i=z i) ∧
      (∀ i, i<K → nextColumns (columnSum y K) K i=columnSum z K i) ∧
      carry (columnSum x K) K=0 ∧ nextWidth (columnSum x K) K=K ∧
      wordPrefix (columnSum x K) 5=[1,4,12,11,10+eta] ∧
      wordPrefix (carry (columnSum x K)) 6=[0,0,0,1,1,1] ∧
      wordPrefix (fun i => carry (columnSum x K) (K-i)) 6=[0,0,1,1,1,0] ∧
      (∀ i, i<K → output (columnSum x K) i=y i) ∧
      (∀ i, i<K → nextColumns (columnSum x K) K i=columnSum y K i) := by
  exact supplied_nongrowing_zero_one_five_ancestry s K eta z v hs hK hz hc heta hcols hp

#print axioms P196Research82.BWideCThreeNongrowingZeroOne.supplied_nongrowing_zero_one_five_ancestry

example
    (s K eta : Nat) (z v : Nat → Nat)
    (hs : 3≤s) (hK : 7≤K)
    (hz : Canonical (orbit 196 s) z K)
    (hc : carry (columnSum z K) K=0) (heta : eta≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 5=[9,17,1,17,6+9*eta]) :
    (eta=0 → columnSum v K 5=18) ∧
    (eta=1 → 8≤columnSum v K 5 ∧ columnSum v K 5≤15) := by
  exact supplied_nongrowing_zero_one_next_column s K eta z v hs hK hz hc heta hcols hprefix

#print axioms P196Research82.BWideCThreeNongrowingZeroOne.supplied_nongrowing_zero_one_next_column

example
    (s K eta p : Nat) (z v : Nat → Nat)
    (hs : 3≤s) (hK : 7≤K)
    (hz : Canonical (orbit 196 s) z K)
    (hc : carry (columnSum z K) K=0)
    (heta : eta≤1) (hp : p≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 6=
      [9,17,1,17,6+9*eta,3+9*p]) :
    eta=1 ∧ p=1 := by
  exact supplied_nongrowing_zero_one_sixth_forces_one_bits s K eta p z v hs hK hz hc heta hp hcols hprefix

#print axioms P196Research82.BWideCThreeNongrowingZeroOne.supplied_nongrowing_zero_one_sixth_forces_one_bits

example
    (t K eta p : Nat) (z v : Nat → Nat)
    (ht : 110≤t) (hK : 28≤K)
    (hz : Canonical (orbit 196 (t-6)) z K)
    (hc : carry (columnSum z K) K=0)
    (heta : eta≤1) (hp : p≤1)
    (hcols : ∀ i, i<K →
      nextColumns (columnSum z K) K i=columnSum v K i)
    (hprefix : wordPrefix (columnSum v K) 6=
      [9,17,1,17,6+9*eta,3+9*p]) :
    eta=1 ∧ p=1 := by
  exact late_supplied_nongrowing_zero_one_sixth_forces_one_bits t K eta p z v ht hK hz hc heta hp hcols hprefix

#print axioms P196Research82.BWideCThreeNongrowingZeroOne.late_supplied_nongrowing_zero_one_sixth_forces_one_bits

