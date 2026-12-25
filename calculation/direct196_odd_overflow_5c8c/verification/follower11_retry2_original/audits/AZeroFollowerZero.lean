import P196.Direct196Overflow.AZeroFollowerZero
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow Direct196Overflow.AZeroFollowerZero
set_option autoImplicit false
set_option Elab.async false

example : ∀ (h g f : Nat → Nat) (K L i : Nat)
    (_hah : Admissible K h) (_hag : Admissible L g)
    (_hwidth : K + 1 = L) (_hi : 1 ≤ i) (_hfit : i + 1 < K)
    (_hch : DecimalDigits.carry h K = 1)
    (_hcg : DecimalDigits.carry g L = 0)
    (_hhg : ∀ j, j < L → nextColumns h K j = g j)
    (_hgf : ∀ j, j < L → nextColumns g L j = f j)
    (_hhprev : h (i - 1) = 9)
    (_hhlo : DecimalDigits.carry h i = 1)
    (_hgzero : g (i - 1) = 0) (_hfzero : f (i - 1) = 0)
    (_hA : f i = 5 ∨ f i = 14)
    (_hB : f (i + 1) = 5 ∨ f (i + 1) = 14),
    f i = 14 ∧ f (i + 1) = 14 ∧
      g i = 7 ∧ g (i + 1) = 7 ∧
      DecimalDigits.carry g i = 0 ∧
      DecimalDigits.carry g (i + 1) = 0 ∧
      DecimalDigits.carry g (i + 2) = 0 ∧
      DecimalDigits.carry g (L - i) = 0 ∧
      DecimalDigits.carry g (L - 1 - i) = 0 ∧
      DecimalDigits.carry g (L - 1 - (i + 1)) = 0 :=
  @AZeroFollowerZero.same_zero_tail_fourteens

example : ∀ (t L m a b : Nat) (d : Nat → Nat)
    (_ht : 102 ≤ t) (_hfit : m + 6 ≤ L)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b])
    (_ha : a = 5 ∨ a = 14) (_hb : b = 5 ∨ b = 14),
    ∃ g h : Nat → Nat,
      Canonical (orbit 196 (t - 1)) g L ∧
      DecimalDigits.carry (columnSum g L) L = 0 ∧
      wordPrefix (columnSum g L) (m + 3) =
        [7,7] ++ List.replicate (m + 1) 0 ∧
      Canonical (orbit 196 (t - 2)) h (L - 1) ∧
      DecimalDigits.carry (columnSum h (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum h (L - 1)) (m + 3) =
        [16] ++ List.replicate (m + 2) 9 ∧
      (∀ j, j < L →
        nextColumns (columnSum g L) L j = columnSum d L j) ∧
      (∀ j, j < L →
        nextColumns (columnSum h (L - 1)) (L - 1) j = columnSum g L j) ∧
      a = 14 ∧ b = 14 ∧
      columnSum g L (m + 3) = 7 ∧ columnSum g L (m + 4) = 7 ∧
      DecimalDigits.carry (columnSum g L) (m + 3) = 0 ∧
      DecimalDigits.carry (columnSum g L) (m + 4) = 0 ∧
      DecimalDigits.carry (columnSum g L) (m + 5) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - (m + 3)) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - 1 - (m + 3)) = 0 ∧
      DecimalDigits.carry (columnSum g L) (L - 1 - (m + 4)) = 0 ∧
      columnSum h (L - 1) (m + 2) = 9 ∧
      DecimalDigits.carry (columnSum h (L - 1)) (m + 3) = 1 :=
  @AZeroFollowerZero.actual_tail_fourteens_history

example : ∀ (t L m : Nat) (d : Nat → Nat)
    (_ht : 102 ≤ t) (_hfit : m + 6 ≤ L)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hrows : wordPrefix (columnSum d L) (m + 5) ∈
      ASecondZeroSurvivors.rowsZeroSurvivors m),
    wordPrefix (columnSum d L) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [14,14] :=
  @AZeroFollowerZero.actual_zero_survivor_unique

#print axioms AZeroFollowerZero.same_zero_tail_fourteens
#print axioms AZeroFollowerZero.actual_tail_fourteens_history
#print axioms AZeroFollowerZero.actual_zero_survivor_unique
