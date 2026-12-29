import PFiveFourFifteenNineCanonical
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
open P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (N z : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hz : z=13 ∨ z=14)
    (hGrow : carry q N=1)
    (hWord : nextColumns q N 0=5 ∧ nextColumns q N 1=4 ∧
      nextColumns q N 2=15 ∧ nextColumns q N 3=9 ∧ nextColumns q N 4=z) :
    (carry q N = 1 ∧ q 0 = 14 ∧ q 1 = 9 ∧ q 2 = 5 ∧
  carry q 0 = 0 ∧ carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 0 ∧
  backCarry q N 0 = 1 ∧ backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧
  backCarry q N 5 ≤ 1 ∧
  ((z = 13 ∧
      ((q 3 = 4 ∧ q 4 = 9 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧
          backCarry q N 3 = 0 ∧ backCarry q N 4 = 0 ∧ backCarry q N 5 = 0) ∨
       (q 3 = 4 ∧ q 4 = 18 ∧ carry q 4 = 0 ∧ carry q 5 = 1 ∧
          backCarry q N 3 = 0 ∧ backCarry q N 4 = 1) ∨
       (q 3 = 13 ∧ q 4 = 18 ∧ carry q 4 = 1 ∧ carry q 5 = 1 ∧
          backCarry q N 3 = 1 ∧ backCarry q N 4 = 1))) ∨
    (z = 14 ∧ q 3 = 4 ∧ q 4 = 9 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧
      backCarry q N 3 = 0 ∧ backCarry q N 4 = 1 ∧ backCarry q N 5 = 1))) := by
  exact raw_growing_profile q N z hq hN hz hGrow hWord

example (q : Nat → Nat) (N z : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hp : (carry q N = 1 ∧ q 0 = 14 ∧ q 1 = 9 ∧ q 2 = 5 ∧
  carry q 0 = 0 ∧ carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 0 ∧
  backCarry q N 0 = 1 ∧ backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧
  backCarry q N 5 ≤ 1 ∧
  ((z = 13 ∧
      ((q 3 = 4 ∧ q 4 = 9 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧
          backCarry q N 3 = 0 ∧ backCarry q N 4 = 0 ∧ backCarry q N 5 = 0) ∨
       (q 3 = 4 ∧ q 4 = 18 ∧ carry q 4 = 0 ∧ carry q 5 = 1 ∧
          backCarry q N 3 = 0 ∧ backCarry q N 4 = 1) ∨
       (q 3 = 13 ∧ q 4 = 18 ∧ carry q 4 = 1 ∧ carry q 5 = 1 ∧
          backCarry q N 3 = 1 ∧ backCarry q N 4 = 1))) ∨
    (z = 14 ∧ q 3 = 4 ∧ q 4 = 9 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧
      backCarry q N 3 = 0 ∧ backCarry q N 4 = 1 ∧ backCarry q N 5 = 1)))) :
    nextColumns q N 0=5 ∧ nextColumns q N 1=4 ∧
      nextColumns q N 2=15 ∧ nextColumns q N 3=9 ∧ nextColumns q N 4=z := by
  exact profile_output q N z hq hN hp

example (q : Nat → Nat) (N z : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hz : z=13 ∨ z=14)
    (hGrow : carry q N=1) :
    (nextColumns q N 0=5 ∧ nextColumns q N 1=4 ∧
      nextColumns q N 2=15 ∧ nextColumns q N 3=9 ∧ nextColumns q N 4=z) ↔
    (carry q N = 1 ∧ q 0 = 14 ∧ q 1 = 9 ∧ q 2 = 5 ∧
  carry q 0 = 0 ∧ carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 0 ∧
  backCarry q N 0 = 1 ∧ backCarry q N 1 = 0 ∧ backCarry q N 2 = 0 ∧
  backCarry q N 5 ≤ 1 ∧
  ((z = 13 ∧
      ((q 3 = 4 ∧ q 4 = 9 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧
          backCarry q N 3 = 0 ∧ backCarry q N 4 = 0 ∧ backCarry q N 5 = 0) ∨
       (q 3 = 4 ∧ q 4 = 18 ∧ carry q 4 = 0 ∧ carry q 5 = 1 ∧
          backCarry q N 3 = 0 ∧ backCarry q N 4 = 1) ∨
       (q 3 = 13 ∧ q 4 = 18 ∧ carry q 4 = 1 ∧ carry q 5 = 1 ∧
          backCarry q N 3 = 1 ∧ backCarry q N 4 = 1))) ∨
    (z = 14 ∧ q 3 = 4 ∧ q 4 = 9 ∧ carry q 4 = 0 ∧ carry q 5 = 0 ∧
      backCarry q N 3 = 0 ∧ backCarry q N 4 = 1 ∧ backCarry q N 5 = 1))) := by
  exact raw_growing_profile_iff q N z hq hN hz hGrow

example (p : Nat → Nat) (L z : Nat)
    (hp : Admissible L p) (hL : 5 ≤ L) (hz : z=13 ∨ z=14)
    (hWord : p 0=5 ∧ p 1=4 ∧ p 2=15 ∧ p 3=9 ∧ p 4=z) : 9 ≤ L := by
  exact output_width_nine p L z hp hL hz hWord

example (p : Nat → Nat) (L : Nat)
    (hp : Admissible L p) (hL : 9 ≤ L) (h4 : p 4=13) : 10 ≤ L := by
  exact tail_thirteen_width_ten p L hp hL h4

example (n t : Nat) (ht : 1 ≤ t) (q p : Nat → Nat) (N L z : Nat)
    (hq : Canonical (orbit n (t-1)) q N) (hp : Canonical (orbit n t) p L)
    (hL : 5 ≤ L) (hz : z=13 ∨ z=14)
    (hGrow : carry (columnSum q N) N=1)
    (hWord : columnSum p L 0=5 ∧ columnSum p L 1=4 ∧
      columnSum p L 2=15 ∧ columnSum p L 3=9 ∧ columnSum p L 4=z) :
    9 ≤ L ∧ 8 ≤ N ∧ (z=13 → 10 ≤ L ∧ 9 ≤ N) ∧
    N+1=L ∧ nextWidth (columnSum q N) N=L ∧
    (∀ i, i<L → nextColumns (columnSum q N) N i=columnSum p L i) ∧
    (carry (columnSum q N) N = 1 ∧ (columnSum q N) 0 = 14 ∧ (columnSum q N) 1 = 9 ∧ (columnSum q N) 2 = 5 ∧
  carry (columnSum q N) 0 = 0 ∧ carry (columnSum q N) 1 = 1 ∧ carry (columnSum q N) 2 = 1 ∧ carry (columnSum q N) 3 = 0 ∧
  backCarry (columnSum q N) N 0 = 1 ∧ backCarry (columnSum q N) N 1 = 0 ∧ backCarry (columnSum q N) N 2 = 0 ∧
  backCarry (columnSum q N) N 5 ≤ 1 ∧
  ((z = 13 ∧
      (((columnSum q N) 3 = 4 ∧ (columnSum q N) 4 = 9 ∧ carry (columnSum q N) 4 = 0 ∧ carry (columnSum q N) 5 = 0 ∧
          backCarry (columnSum q N) N 3 = 0 ∧ backCarry (columnSum q N) N 4 = 0 ∧ backCarry (columnSum q N) N 5 = 0) ∨
       ((columnSum q N) 3 = 4 ∧ (columnSum q N) 4 = 18 ∧ carry (columnSum q N) 4 = 0 ∧ carry (columnSum q N) 5 = 1 ∧
          backCarry (columnSum q N) N 3 = 0 ∧ backCarry (columnSum q N) N 4 = 1) ∨
       ((columnSum q N) 3 = 13 ∧ (columnSum q N) 4 = 18 ∧ carry (columnSum q N) 4 = 1 ∧ carry (columnSum q N) 5 = 1 ∧
          backCarry (columnSum q N) N 3 = 1 ∧ backCarry (columnSum q N) N 4 = 1))) ∨
    (z = 14 ∧ (columnSum q N) 3 = 4 ∧ (columnSum q N) 4 = 9 ∧ carry (columnSum q N) 4 = 0 ∧ carry (columnSum q N) 5 = 0 ∧
      backCarry (columnSum q N) N 3 = 0 ∧ backCarry (columnSum q N) N 4 = 1 ∧ backCarry (columnSum q N) N 5 = 1))) := by
  exact canonical_supplied_growing_q_profile n t ht q p N L z hq hp hL hz hGrow hWord

#print axioms raw_growing_profile
#print axioms profile_output
#print axioms raw_growing_profile_iff
#print axioms output_width_nine
#print axioms tail_thirteen_width_ten
#print axioms canonical_supplied_growing_q_profile
