import P196.Direct196Nongrowth.NongrowthOddCountParity
import P196.Direct196Nongrowth.Actual1110OddCount
import P196.Direct196Nongrowth.Original1110NoncontiguousWitness

set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal RunAncestry

example
    (p : Nat → Nat) (L k : Nat)
    (hp : Admissible L p) (hng : carry p L = 0)
    (hk : k ≤ L)
    (hn : ∀ j, j < k → nextColumns p L j ≠ 9) :
    Direct196Nongrowth.oddCoefficientCount (nextColumns p L) k % 2 =
      (carry p k + carry p (L - k)) % 2 :=
  Direct196Nongrowth.nongrowth_odd_prefix_cut_parity p L k hp hng hk hn

example
    (p : Nat → Nat) (H : Nat)
    (hp : Admissible (2 * H) p) (hng : carry p (2 * H) = 0)
    (hn : ∀ j, j < 2 * H → nextColumns p (2 * H) j ≠ 9) :
    Direct196Nongrowth.oddCoefficientCount (nextColumns p (2 * H)) H % 2 = 0 :=
  Direct196Nongrowth.nongrowth_even_width_odd_count p H hp hng hn

#print axioms Direct196Nongrowth.nongrowth_odd_prefix_cut_parity
#print axioms Direct196Nongrowth.nongrowth_even_width_odd_count

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

example (t H : Nat) (d r : Nat → Nat)
    (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d (2 * H))
    (hrep : ∀ i, i < 2 * H → columnSum d (2 * H) i = r i)
    (hgrammar : Direct196Nongrowth.Original1110Grammar r (2 * H))
    (hnine : ∀ i, i < 2 * H → r i ≠ 9) :
    Direct196Nongrowth.oddCoefficientCount r H % 2 = 0 ∧
    ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 1)) f (2 * H) ∧
      carry (columnSum f (2 * H)) (2 * H) = 0 ∧
      ∀ i, i < 2 * H →
        nextColumns (columnSum f (2 * H)) (2 * H) i = r i :=
  Direct196Nongrowth.actual196_original1110_nonnine_halfcount
    t H d r ht hcan hrep hgrammar hnine

#print axioms Direct196Nongrowth.actual196_original1110_nonnine_halfcount

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false

example :
    let n : Nat := 91010101010100010101010109
    let d : Nat → Nat := fun i => n / 10 ^ i % 10
    let r : Nat → Nat := fun i =>
      if i = 0 ∨ i = 25 then 18 else if i = 12 ∨ i = 13 then 0 else 1
    Canonical n d 26 ∧
    (∀ i, i < 26 → columnSum d 26 i = r i) ∧
    n % 11 = 0 ∧ n % 9 = 2 ∧ n % 3 ≠ 0 ∧
    (carry r 26 = 1 ∧
      carry (nextColumns r 26) 27 = 1 ∧
      carry (nextColumns (nextColumns r 26) 27) 28 = 1 ∧
      carry (nextColumns (nextColumns (nextColumns r 26) 27) 28) 29 = 0) ∧
    Original1110Grammar r 26 ∧
    (List.range 5).map (orbit n) =
      [n,181111111111100111111111128,1002222222222101222222222309,
       10034444444443113444444444310,11378888888874247888888887311] ∧
    (∀ t : Fin 4, ¬ Palindrome (orbit n t.val)) ∧
    Palindrome (orbit n 4) ∧
    (∀ i, i < 26 → r i ≠ 9) ∧
    oddCoefficientCount r 13 = 11 ∧
    (∀ a, 2 * a < 26 →
      ¬ (∀ j, a ≤ j → j < 26 - a → r j % 2 = 1)) ∧
    ¬ (∃ (p : Nat → Nat) (U : Nat),
      Admissible U p ∧ nextWidth p U = 26 ∧
        ∀ i, i < 26 → nextColumns p U i = r i) :=
  Direct196Nongrowth.original1110_noncontiguous_nonimage_witness

#print axioms Direct196Nongrowth.original1110_noncontiguous_nonimage_witness

end Direct196Nongrowth
