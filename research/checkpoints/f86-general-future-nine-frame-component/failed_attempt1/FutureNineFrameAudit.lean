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
    (q (i + 1) = 9 → Frame q L (i + 1)) := frame_next_support_and_nine_preservation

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
    Frame q L 25 := frame25_from_selected_history

#print axioms frame25_from_selected_history

