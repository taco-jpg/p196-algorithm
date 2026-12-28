import FutureNineGlobalCuts
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.FutureNineFrame P196.Research.FutureNineFirstExit P196.Research.FutureNineGlobalCuts
set_option autoImplicit false
set_option Elab.async false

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
    carry (nextColumns q L) ((L + 1) - (i + 1)) = 0 := same_frame_reflected_b_zero q L i hq hB hi hg hB0 hC0 hsmall hFrame

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : (q i = 9 ∧ carry q i = 0 ∧ carry q (L - i) = 1 ∧
  nextColumns q L i = 9 ∧ carry (nextColumns q L) i = 1 ∧
  carry (nextColumns (nextColumns q L) (L + 1)) i = 0)) :
    carry (nextColumns q L) ((L + 1) - (i + 1)) = 0 := same_frame_reflected_b_zero q L i hq hB hi hg hB0 hC0 hsmall hFrame

#print axioms same_frame_reflected_b_zero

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
    Frame q L i ∧
    carry (nextColumns q L) ((L + 1) - (i + 1)) = 0 ∧
    nextColumns (nextColumns q L) (L + 1) i = 9 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - (i + 1)) = 1 := same_frame_future_cuts q L i hq hB hi hg hB0 hC0 hsmall hFrame

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : (q i = 9 ∧ carry q i = 0 ∧ carry q (L - i) = 1 ∧
  nextColumns q L i = 9 ∧ carry (nextColumns q L) i = 1 ∧
  carry (nextColumns (nextColumns q L) (L + 1)) i = 0)) :
    (q i = 9 ∧ carry q i = 0 ∧ carry q (L - i) = 1 ∧
  nextColumns q L i = 9 ∧ carry (nextColumns q L) i = 1 ∧
  carry (nextColumns (nextColumns q L) (L + 1)) i = 0) ∧
    carry (nextColumns q L) ((L + 1) - (i + 1)) = 0 ∧
    nextColumns (nextColumns q L) (L + 1) i = 9 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - (i + 1)) = 1 := same_frame_future_cuts q L i hq hB hi hg hB0 hC0 hsmall hFrame

#print axioms same_frame_future_cuts

