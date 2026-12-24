import P196.Direct196Nongrowth.TripleProductSpacers
import P196.Direct196Nongrowth.TripleProductProfiles

/-!
The all-length six-nine-six obstruction applies to one complete physical
profile and to the same ordinary196 history with four nongrowth additions
ending in a palindrome. Both consumers reuse the public whole-word path
theorems directly. Every spacer edge keeps the original shared state.
-/
namespace Direct196Nongrowth.TripleProductSpacerProfiles

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Agent9.InverseFibers
open Direct196Nongrowth.TripleProduct
open Direct196Nongrowth.TripleProductProfiles

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- No physical occurrence of 6, followed by k nines, followed by 6.
The k=0 case is included; no parity or midpoint restriction is added. -/
theorem three_nongrowth_six_nine_spacers_impossible
    (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 0)
    (hc2 : carry (nextColumns (nextColumns q L) L) L = 0)
    (hsmall : ∀ j, j < L →
      nextColumns (nextColumns (nextColumns q L) L) L j ≤ 9)
    (i k : Nat) (hi : i + 1 + k < L)
    (hleft : q i = 6)
    (hmid : ∀ j, j < k → q (i + 1 + j) = 9)
    (hright : q (i + 1 + k) = 6) : False := by
  obtain ⟨s, _, _, hedge⟩ :=
    three_nongrowth_product_path q L hq hs hc0 hc1 hc2 hsmall
  let u : Nat → ProductState := fun j => s (i + 1 + j)
  have heleft : edgeB (6 : Symbol) (s i) (u 0) = true := by
    simpa only [hleft, u, Nat.add_zero] using hedge i (by omega)
  have hemid : ∀ j, j < k →
      edgeB (9 : Symbol) (u j) (u (j + 1)) = true := by
    intro j hj
    have he : edgeB (9 : Symbol) (s (i + 1 + j))
        (s (i + 1 + j + 1)) = true := by
      simpa only [hmid j hj] using hedge (i + 1 + j) (by omega)
    simpa only [u, Nat.add_assoc] using he
  have heright : edgeB (6 : Symbol) (u k)
      (s (i + 1 + k + 1)) = true := by
    simpa only [hright, u] using hedge (i + 1 + k) hi
  exact TripleProductSpacers.six_nine_spacers_impossible k (s i)
    (s (i + 1 + k + 1)) u heleft hemid heright

/-- The obstruction retains the actual canonical196 source, all four true
zero terminal carries, and the supplied palindrome at the fourth successor.
The shifted state stream is taken from the SAME public ordinary-history path. -/
theorem actual196_four_nongrowth_six_nine_spacers_impossible
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hc3 : carry
      (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 0)
    (hpal : Palindrome (orbit 196 (t + 4)))
    (i k : Nat) (hi : i + 1 + k < L)
    (hleft : columnSum d L i = 6)
    (hmid : ∀ j, j < k → columnSum d L (i + 1 + j) = 9)
    (hright : columnSum d L (i + 1 + k) = 6) : False := by
  obtain ⟨s, _, _, hedge⟩ :=
    actual196_four_nongrowth_product_path t L d hcan hc0 hc1 hc2 hc3 hpal
  let u : Nat → ProductState := fun j => s (i + 1 + j)
  have heleft : edgeB (6 : Symbol) (s i) (u 0) = true := by
    simpa only [hleft, u, Nat.add_zero] using hedge i (by omega)
  have hemid : ∀ j, j < k →
      edgeB (9 : Symbol) (u j) (u (j + 1)) = true := by
    intro j hj
    have he : edgeB (9 : Symbol) (s (i + 1 + j))
        (s (i + 1 + j + 1)) = true := by
      simpa only [hmid j hj] using hedge (i + 1 + j) (by omega)
    simpa only [u, Nat.add_assoc] using he
  have heright : edgeB (6 : Symbol) (u k)
      (s (i + 1 + k + 1)) = true := by
    simpa only [hright, u] using hedge (i + 1 + k) hi
  exact TripleProductSpacers.six_nine_spacers_impossible k (s i)
    (s (i + 1 + k + 1)) u heleft hemid heright

#print axioms three_nongrowth_six_nine_spacers_impossible
#print axioms actual196_four_nongrowth_six_nine_spacers_impossible

end Direct196Nongrowth.TripleProductSpacerProfiles
