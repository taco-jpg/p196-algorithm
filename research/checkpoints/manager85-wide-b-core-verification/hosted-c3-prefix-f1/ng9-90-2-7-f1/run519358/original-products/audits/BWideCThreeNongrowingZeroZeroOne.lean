import P196Research82.BWideCThreeNongrowingZeroZeroOne

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (a : Nat → Nat) (K p : Nat) (ha : Admissible K a)
    (hc : carry a K=0)
    (hK : 6≤K) (hp : p≤1)
    (hprefix : wordPrefix (nextColumns a K) 6=[9,17,1,8,15,3+9*p]) :
    wordPrefix a 6=[4,18,10,3,17,11+4*p] ∧
    wordPrefix (carry a) 7=[0,0,1,1,0,1,1] ∧
    wordPrefix (fun i => carry a (K-i)) 7=[0,1,1,0,1,1,p] := by
  exact P196Research82.BWideCThreeNongrowingZeroZeroOne.nongrowing_zero_zero_one_prefix_six a K p ha hc hK hp hprefix

#print axioms P196Research82.BWideCThreeNongrowingZeroZeroOne.nongrowing_zero_zero_one_prefix_six

example
    (a : Nat → Nat) (K p : Nat) (ha : Admissible K a)
    (hK : 6≤K) (hp : p≤1)
    (hprefix : wordPrefix (nextColumns a K) 6=[1,4,12,10,8,17+p]) :
    carry a K=1 ∧ p=0 ∧
    ∃ b c d : Nat, b≤1 ∧ c≤1 ∧ d≤1 ∧
      wordPrefix a 6=[10,3+9*b,9+9*c,1+9*d,7,9] ∧
      wordPrefix (carry a) 7=[0,1,b,c,d,0,0] ∧
      wordPrefix (fun i => carry a (K-i)) 7=[1,b,c,d,0,1,1] ∧
      (c=0 → b=0 ∧ d=0) := by
  exact P196Research82.BWideCThreeNongrowingZeroZeroOne.incoming_one_four_twelve_ten_eight_terminal a K p ha hK hp hprefix

#print axioms P196Research82.BWideCThreeNongrowingZeroZeroOne.incoming_one_four_twelve_ten_eight_terminal

example
    (s W p : Nat) (z v : Nat → Nat)
    (hs : 3≤s) (hW : 7≤W)
    (hz : Canonical (orbit 196 s) z W)
    (hc : carry (columnSum z W) W=0) (hp : p≤1)
    (hcols : ∀ i, i<W →
      nextColumns (columnSum z W) W i=columnSum v W i)
    (hprefix : wordPrefix (columnSum v W) 6=[9,17,1,8,15,3+9*p]) :
    p=0 ∧
    wordPrefix (columnSum z W) 6=[4,18,10,3,17,11+4*p] ∧
    wordPrefix (carry (columnSum z W)) 7=[0,0,1,1,0,1,1] ∧
    wordPrefix (fun i => carry (columnSum z W) (W-i)) 7=[0,1,1,0,1,1,p] ∧
    (∀ i, i<W → nextColumns (columnSum z W) W i=columnSum v W i) ∧
    ∃ y x r : Nat → Nat,
      Canonical (orbit 196 (s-1)) y W ∧
      carry (columnSum y W) W=0 ∧ nextWidth (columnSum y W) W=W ∧
      wordPrefix (columnSum y W) 6=[2,9,5,1,18,15+2*p] ∧
      wordPrefix (carry (columnSum y W)) 7=[0,0,0,0,0,1,1] ∧
      wordPrefix (fun i => carry (columnSum y W) (W-i)) 7=[0,0,0,0,1,1,0] ∧
      (∀ i, i<W → output (columnSum y W) i=z i) ∧
      (∀ i, i<W → nextColumns (columnSum y W) W i=columnSum z W i) ∧
      Canonical (orbit 196 (s-2)) x W ∧
      carry (columnSum x W) W=0 ∧ nextWidth (columnSum x W) W=W ∧
      wordPrefix (columnSum x W) 6=[1,4,12,10,8,17+p] ∧
      wordPrefix (carry (columnSum x W)) 7=[0,0,0,1,1,0,1] ∧
      wordPrefix (fun i => carry (columnSum x W) (W-i)) 7=[0,0,1,1,0,1,1] ∧
      (∀ i, i<W → output (columnSum x W) i=y i) ∧
      (∀ i, i<W → nextColumns (columnSum x W) W i=columnSum y W i) ∧
      Canonical (orbit 196 (s-3)) r (W-1) ∧
      carry (columnSum r (W-1)) (W-1)=1 ∧
      nextWidth (columnSum r (W-1)) (W-1)=W ∧
      (∀ i, i<W → extended (columnSum r (W-1)) (W-1) i=x i) ∧
      (∀ i, i<W → nextColumns (columnSum r (W-1)) (W-1) i=columnSum x W i) ∧
      (∃ b c d : Nat, b≤1 ∧ c≤1 ∧ d≤1 ∧
        wordPrefix (columnSum r (W-1)) 6=[10,3+9*b,9+9*c,1+9*d,7,9] ∧
        wordPrefix (carry (columnSum r (W-1))) 7=[0,1,b,c,d,0,0] ∧
        wordPrefix (fun i => carry (columnSum r (W-1)) ((W-1)-i)) 7=
          [1,b,c,d,0,1,1] ∧
        (c=0 → b=0 ∧ d=0)) := by
  exact P196Research82.BWideCThreeNongrowingZeroZeroOne.supplied_nongrowing_zero_zero_one_sixth_bit s W p z v hs hW hz hc hp hcols hprefix

#print axioms P196Research82.BWideCThreeNongrowingZeroZeroOne.supplied_nongrowing_zero_zero_one_sixth_bit

example
    (t W p : Nat) (z v : Nat → Nat)
    (ht : 110≤t) (hW : 28≤W)
    (hz : Canonical (orbit 196 (t-6)) z W)
    (hc : carry (columnSum z W) W=0) (hp : p≤1)
    (hcols : ∀ i, i<W →
      nextColumns (columnSum z W) W i=columnSum v W i)
    (hprefix : wordPrefix (columnSum v W) 6=[9,17,1,8,15,3+9*p]) :
    p=0 ∧
    wordPrefix (columnSum z W) 6=[4,18,10,3,17,11+4*p] ∧
    wordPrefix (carry (columnSum z W)) 7=[0,0,1,1,0,1,1] ∧
    wordPrefix (fun i => carry (columnSum z W) (W-i)) 7=[0,1,1,0,1,1,p] ∧
    (∀ i, i<W → nextColumns (columnSum z W) W i=columnSum v W i) ∧
    ∃ y x r : Nat → Nat,
      Canonical (orbit 196 (t-7)) y W ∧
      carry (columnSum y W) W=0 ∧ nextWidth (columnSum y W) W=W ∧
      wordPrefix (columnSum y W) 6=[2,9,5,1,18,15+2*p] ∧
      wordPrefix (carry (columnSum y W)) 7=[0,0,0,0,0,1,1] ∧
      wordPrefix (fun i => carry (columnSum y W) (W-i)) 7=[0,0,0,0,1,1,0] ∧
      (∀ i, i<W → output (columnSum y W) i=z i) ∧
      (∀ i, i<W → nextColumns (columnSum y W) W i=columnSum z W i) ∧
      Canonical (orbit 196 (t-8)) x W ∧
      carry (columnSum x W) W=0 ∧ nextWidth (columnSum x W) W=W ∧
      wordPrefix (columnSum x W) 6=[1,4,12,10,8,17+p] ∧
      wordPrefix (carry (columnSum x W)) 7=[0,0,0,1,1,0,1] ∧
      wordPrefix (fun i => carry (columnSum x W) (W-i)) 7=[0,0,1,1,0,1,1] ∧
      (∀ i, i<W → output (columnSum x W) i=y i) ∧
      (∀ i, i<W → nextColumns (columnSum x W) W i=columnSum y W i) ∧
      Canonical (orbit 196 (t-9)) r (W-1) ∧
      carry (columnSum r (W-1)) (W-1)=1 ∧
      nextWidth (columnSum r (W-1)) (W-1)=W ∧
      (∀ i, i<W → extended (columnSum r (W-1)) (W-1) i=x i) ∧
      (∀ i, i<W → nextColumns (columnSum r (W-1)) (W-1) i=columnSum x W i) ∧
      (∃ b c d : Nat, b≤1 ∧ c≤1 ∧ d≤1 ∧
        wordPrefix (columnSum r (W-1)) 6=[10,3+9*b,9+9*c,1+9*d,7,9] ∧
        wordPrefix (carry (columnSum r (W-1))) 7=[0,1,b,c,d,0,0] ∧
        wordPrefix (fun i => carry (columnSum r (W-1)) ((W-1)-i)) 7=
          [1,b,c,d,0,1,1] ∧
        (c=0 → b=0 ∧ d=0)) := by
  exact P196Research82.BWideCThreeNongrowingZeroZeroOne.late_supplied_nongrowing_zero_zero_one_sixth_bit t W p z v ht hW hz hc hp hcols hprefix

#print axioms P196Research82.BWideCThreeNongrowingZeroZeroOne.late_supplied_nongrowing_zero_zero_one_sixth_bit
