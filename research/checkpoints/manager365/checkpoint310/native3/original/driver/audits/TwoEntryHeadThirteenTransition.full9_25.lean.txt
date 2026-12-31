import P196.Direct196Nongrowth.TwoEntryHeadThirteenTransition

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge CarryHistory
open Direct196Nongrowth.TwoEntryHeadThirteenTransition

set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (q : Nat → Nat) :
    HeadThirteenSafe L q ↔ (q 0 ≠ 13 ∨
    ∃ i, 0 < i ∧ i < L ∧
      ¬ Direct196History100.AllowedPair (q (i - 1)) (q i)) := Iff.rfl

example (L : Nat) (q : Nat → Nat) :
    ForwardBackground L q ↔ (Admissible L q ∧ 47 ≤ L ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) := Iff.rfl

example (L : Nat) (q : Nat → Nat) (hbg : ForwardBackground L q) :
    ForwardBackground (nextWidth q L) (nextColumns q L) :=
  background_next L q hbg

example (L : Nat) (q : Nat → Nat) (hL : 0 < L) (hg : carry q L = 1) :
    nextColumns q L 0 ≤ 10 :=
  growth_head_le_ten L q hL hg

example (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (hg : carry q L = 0) :
    nextColumns q L 0 = 13 ↔ q 0 = 6 ∧ carry q (L - 1) = 1 :=
  nongrowth_head_thirteen_iff L q ha hg

example (L : Nat) (q : Nat → Nat) (ha : Admissible L q) :
    HeadThirteenSafe (nextWidth q L) (nextColumns q L) ↔
      ((carry q L = 0 ∧ q 0 = 6 ∧ carry q (L - 1) = 1) →
        ∃ i, 0 < i ∧ i < nextWidth q L ∧
          ¬ Direct196History100.AllowedPair
            (nextColumns q L (i - 1)) (nextColumns q L i)) :=
  next_safe_iff_boundary L q ha

example (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L)
    (hhead : columnSum d L 0 = 13) :
    ∃ e K, Canonical (orbit 196 (t - 1)) e K ∧
      K = L ∧ carry (columnSum e K) K = 0 ∧
      columnSum e K 0 = 6 ∧ carry (columnSum e K) (K - 1) = 1 ∧
      ∀ i, i < L →
        nextColumns (columnSum e K) K i = columnSum d L i :=
  actual_head_thirteen_predecessor t L d ht hcan hhead

example (i : Nat) :
    earlyDigit i = ([5,7,6,1] : List Nat).getD i 0 := rfl

example :
    Canonical 1675 earlyDigit 4 ∧
    orbit 196 2 = 1675 ∧ orbit 196 3 = 7436 ∧ step 1675 = 7436 ∧
    ¬ Palindrome 1675 ∧ ¬ Palindrome 7436 ∧
    columnSum earlyDigit 4 0 = 6 ∧
    carry (columnSum earlyDigit 4) 4 = 0 ∧
    carry (columnSum earlyDigit 4) 3 = 1 ∧
    nextWidth (columnSum earlyDigit 4) 4 = 4 ∧
    HeadThirteenSafe 4 (columnSum earlyDigit 4) ∧
    ¬ HeadThirteenSafe 4 (nextColumns (columnSum earlyDigit 4) 4) := early_actual_step_failure

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenTransition.HeadThirteenSafe
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenTransition.ForwardBackground
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenTransition.background_next
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenTransition.growth_head_le_ten
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenTransition.nongrowth_head_thirteen_iff
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenTransition.next_safe_iff_boundary
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenTransition.actual_head_thirteen_predecessor
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenTransition.earlyDigit
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenTransition.early_actual_step_failure
