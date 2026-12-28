import FutureNineFirstExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.FutureNineFrame P196.Research.FutureNineFirstExit
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L i n : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hEnd : i + n < L) (hFrame : Frame q L i) :
    (Frame q L (i + n) ∧ ∀ k, k ≤ n → q (i + k) = 9) ∨
    (∃ k, 1 ≤ k ∧ k ≤ n ∧ (∀ r, r < k → q (i + r) = 9) ∧
      (q (i + k) = 14 ∨ q (i + k) = 15 ∨ q (i + k) = 16)) := frame_interval_or_first_exit q L i n hq hB hg hB0 hC0 hsmall hEnd hFrame

#print axioms frame_interval_or_first_exit

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 0 < L) :
    ¬ Frame q L (L - 1) := frame_at_last_column_impossible q L hq hL

#print axioms frame_at_last_column_impossible

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : Frame q L i) :
    ∃ j, i < j ∧ j < L ∧ (∀ k, i ≤ k → k < j → q k = 9) ∧
      (q j = 14 ∨ q j = 15 ∨ q j = 16) := actual_frame_has_first_exit q L i hq hB hi hg hB0 hC0 hsmall hFrame

#print axioms actual_frame_has_first_exit

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 26 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) :
    27 ≤ L ∧ ∃ j, 25 < j ∧ j < L ∧ (∀ k, 25 ≤ k → k < j → q k = 9) ∧
      (q j = 14 ∨ q j = 15 ∨ q j = 16) := selected_history_has_first_exit q L hq hB hL hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25

#print axioms selected_history_has_first_exit

-- Expanded literal Frame examples.
example
    (q : Nat → Nat) (L i n : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hEnd : i + n < L) (hFrame : (q i = 9 ∧ carry q i = 0 ∧ carry q (L - i) = 1 ∧ nextColumns q L i = 9 ∧ carry (nextColumns q L) i = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) i = 0)) :
    ((q (i + n) = 9 ∧ carry q (i + n) = 0 ∧ carry q (L - (i + n)) = 1 ∧ nextColumns q L (i + n) = 9 ∧ carry (nextColumns q L) (i + n) = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) (i + n) = 0) ∧ ∀ k, k ≤ n → q (i + k) = 9) ∨
    (∃ k, 1 ≤ k ∧ k ≤ n ∧ (∀ r, r < k → q (i + r) = 9) ∧
      (q (i + k) = 14 ∨ q (i + k) = 15 ∨ q (i + k) = 16)) := frame_interval_or_first_exit q L i n hq hB hg hB0 hC0 hsmall hEnd hFrame

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 0 < L) :
    ¬ (q (L - 1) = 9 ∧ carry q (L - 1) = 0 ∧ carry q (L - (L - 1)) = 1 ∧ nextColumns q L (L - 1) = 9 ∧ carry (nextColumns q L) (L - 1) = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) (L - 1) = 0) := frame_at_last_column_impossible q L hq hL

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : (q i = 9 ∧ carry q i = 0 ∧ carry q (L - i) = 1 ∧ nextColumns q L i = 9 ∧ carry (nextColumns q L) i = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) i = 0)) :
    ∃ j, i < j ∧ j < L ∧ (∀ k, i ≤ k → k < j → q k = 9) ∧
      (q j = 14 ∨ q j = 15 ∨ q j = 16) := actual_frame_has_first_exit q L i hq hB hi hg hB0 hC0 hsmall hFrame

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 26 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) :
    27 ≤ L ∧ ∃ j, 25 < j ∧ j < L ∧ (∀ k, 25 ≤ k → k < j → q k = 9) ∧
      (q j = 14 ∨ q j = 15 ∨ q j = 16) := selected_history_has_first_exit q L hq hB hL hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25

