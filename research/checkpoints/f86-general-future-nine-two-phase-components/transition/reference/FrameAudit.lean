import FutureNineFrame
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.FutureNineFrame
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : Frame q L i) :
    (q (i + 1) = 9 ∨ q (i + 1) = 14 ∨ q (i + 1) = 15 ∨ q (i + 1) = 16) ∧
    (q (i + 1) = 9 → Frame q L (i + 1)) := frame_next_support_and_nine_preservation q L i hq hB hi hg hB0 hC0 hsmall hFrame

#print axioms frame_next_support_and_nine_preservation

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
    Frame q L 25 := frame25_from_selected_history q L hq hB hL hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25

#print axioms frame25_from_selected_history

-- Expanded literal Frame examples on the same functions.
example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : (q i = 9 ∧ carry q i = 0 ∧ carry q (L - i) = 1 ∧ nextColumns q L i = 9 ∧ carry (nextColumns q L) i = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) i = 0)) :
    (q (i + 1) = 9 ∨ q (i + 1) = 14 ∨ q (i + 1) = 15 ∨ q (i + 1) = 16) ∧
    (q (i + 1) = 9 → (q (i + 1) = 9 ∧ carry q (i + 1) = 0 ∧ carry q (L - (i + 1)) = 1 ∧ nextColumns q L (i + 1) = 9 ∧ carry (nextColumns q L) (i + 1) = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) (i + 1) = 0)) := frame_next_support_and_nine_preservation q L i hq hB hi hg hB0 hC0 hsmall hFrame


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
    (q 25 = 9 ∧ carry q 25 = 0 ∧ carry q (L - 25) = 1 ∧ nextColumns q L 25 = 9 ∧ carry (nextColumns q L) 25 = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) 25 = 0) := frame25_from_selected_history q L hq hB hL hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25


