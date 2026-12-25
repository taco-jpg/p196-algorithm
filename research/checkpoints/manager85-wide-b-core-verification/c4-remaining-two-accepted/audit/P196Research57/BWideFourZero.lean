import P196Research57.BWideFourZero

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection Direct196Overflow

set_option pp.all true
set_option pp.fullNames true

#check (@P196Research57.BWideFourZero.actual_four_middle_zero :
  ∀ (t L m : Nat) (d e : Nat → Nat),
    110 ≤ t → 4 ≤ m →
    m+4 ≤ L → 2*m+10 ≤ L →
    Canonical (orbit 196 t) d L →
    carry (columnSum d L) L = 1 →
    (∀ s : Nat, s ≤ t → ¬ Palindrome (orbit 196 s)) →
    Palindrome (orbit 196 (t+1)) →
    wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11 →
    Canonical (orbit 196 (t-1)) e L →
    carry (columnSum e L) L = 0 →
    wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m →
    L = 2*(m+4)+4 →
    wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [0,0,0,0] ∧
      ∀ i, i < 4 → e (m+4+i) = 0)

#print axioms P196Research57.BWideFourZero.actual_four_middle_zero

set_option autoImplicit false
set_option Elab.async false

example
    (t L m : Nat) (d e : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hml : m+4 ≤ L) (hwide : 2*m+10 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hgrowth : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hezero : carry (columnSum e L) L = 0)
    (heprefix : wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m)
    (hL : L = 2*(m+4)+4) :
    wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [0,0,0,0] ∧
      (∀ i, i < 4 → e (m+4+i) = 0) ∧
      orbit 196 t % 9 = 8 ∧ t % 6 = 5 ∧ 113 ≤ t :=
  P196Research57.BWideFourZero.actual_four_middle_zero_phase
    t L m d e ht hm hml hwide hcan hgrowth hfirst hpal hp he hezero heprefix hL

#print axioms P196Research57.BWideFourZero.actual_four_middle_zero_phase
