import P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates
set_option autoImplicit false
set_option Elab.async false

example (a b c g x y z : Nat) (hP : ((a) ≤ 18 ∧ (x) ≤ 1 ∧ (y) ≤ 1 ∧ (z) ≤ 1 ∧
  1 = ((a) + (x)) / 10 ∧
  0 = ((b) + (y)) / 10 ∧
  1 = ((c) + (z)) / 10 ∧
  (b) + 10 * ((a) / 10 + 1) = 2 * (a) + (x) ∧
  (c) + 10 * (((b) + 1) / 10) = 2 * (b) + 1 + (y) ∧
  (g) + 10 * ((c) / 10 + 1) = 2 * (c) + (z)))
    (hExit : a ≠ 9) :
    ((a) ≤ 18 ∧ (x) ≤ 1 ∧ (y) ≤ 1 ∧ (z) ≤ 1 ∧
  1 = ((a) + (x)) / 10 ∧
  0 = ((b) + (y)) / 10 ∧
  1 = ((c) + (z)) / 10 ∧
  (b) + 10 * ((a) / 10 + 1) = 2 * (a) + (x) ∧
  (c) + 10 * (((b) + 1) / 10) = 2 * (b) + 1 + (y) ∧
  (g) + 10 * ((c) / 10 + 1) = 2 * (c) + (z)) ∧ ((a) / 10 = 1 ∧
  (((a) = 12 ∧ (b) = 4 + (x) ∧ (c) = 9 + 2 * (x) + (y) ∧ ((b) + 1) / 10 = 0) ∨
   ((a) = 13 ∧ (b) = 6 + (x) ∧ (c) = 13 + 2 * (x) + (y) ∧
     ((b) + 1) / 10 = 0 ∧ (c) / 10 = 1) ∨
   ((a) = 14 ∧ (b) = 8 + (x) ∧ ((b) + 1) / 10 = (x) ∧
     (((x) = 0 ∧ (c) = 17 + (y) ∧ (c) / 10 = 1) ∨
      ((x) = 1 ∧ (y) = 0 ∧ (c) = 9 ∧ (c) / 10 = 0))))) := by
  exact fourth_nine_exit_low_profile a b c g x y z hP hExit

example (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (i) = 0 ∧ carry v (i) = 1 ∧ carry r (i) = 0 ∧
  carry (u) ((L) - (i)) = 1 ∧ carry v ((L) - (i)) = 0 ∧ carry r ((L) - (i)) = 1)) (hExit : u i ≠ 9) :
    (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (i) = 0 ∧ carry v (i) = 1 ∧ carry r (i) = 0 ∧
  carry (u) ((L) - (i)) = 1 ∧ carry v ((L) - (i)) = 0 ∧ carry r ((L) - (i)) = 1) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     ((u i) ≤ 18 ∧ (carry u (L - (i + 1))) ≤ 1 ∧ (carry v (L - (i + 1))) ≤ 1 ∧ (carry r (L - (i + 1))) ≤ 1 ∧
  1 = ((u i) + (carry u (L - (i + 1)))) / 10 ∧
  0 = ((v i) + (carry v (L - (i + 1)))) / 10 ∧
  1 = ((r i) + (carry r (L - (i + 1)))) / 10 ∧
  (v i) + 10 * ((u i) / 10 + 1) = 2 * (u i) + (carry u (L - (i + 1))) ∧
  (r i) + 10 * (((v i) + 1) / 10) = 2 * (v i) + 1 + (carry v (L - (i + 1))) ∧
  (nextColumns r L i) + 10 * ((r i) / 10 + 1) = 2 * (r i) + (carry r (L - (i + 1)))) ∧
     ((u i) / 10 = 1 ∧
  (((u i) = 12 ∧ (v i) = 4 + (carry u (L - (i + 1))) ∧ (r i) = 9 + 2 * (carry u (L - (i + 1))) + (carry v (L - (i + 1))) ∧ ((v i) + 1) / 10 = 0) ∨
   ((u i) = 13 ∧ (v i) = 6 + (carry u (L - (i + 1))) ∧ (r i) = 13 + 2 * (carry u (L - (i + 1))) + (carry v (L - (i + 1))) ∧
     ((v i) + 1) / 10 = 0 ∧ (r i) / 10 = 1) ∨
   ((u i) = 14 ∧ (v i) = 8 + (carry u (L - (i + 1))) ∧ ((v i) + 1) / 10 = (carry u (L - (i + 1))) ∧
     (((carry u (L - (i + 1))) = 0 ∧ (r i) = 17 + (carry v (L - (i + 1))) ∧ (r i) / 10 = 1) ∨
      ((carry u (L - (i + 1))) = 1 ∧ (carry v (L - (i + 1))) = 0 ∧ (r i) = 9 ∧ (r i) / 10 = 0))))) ∧
     carry u (i + 1) = 1 ∧
     carry v (i + 1) = (v i + 1) / 10 ∧
     carry r (i + 1) = r i / 10) := by
  exact neutral_flat_nonnine_next u L i hu hi hcU hcV hcR hState hExit

example (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (i) = 0 ∧ carry v (i) = 1 ∧ carry r (i) = 0 ∧
  carry (u) ((L) - (i)) = 1 ∧ carry v ((L) - (i)) = 0 ∧ carry r ((L) - (i)) = 1)) (hExit : u i ≠ 9)
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i = 9) :
    (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (i) = 0 ∧ carry v (i) = 1 ∧ carry r (i) = 0 ∧
  carry (u) ((L) - (i)) = 1 ∧ carry v ((L) - (i)) = 0 ∧ carry r ((L) - (i)) = 1) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     ((u i) ≤ 18 ∧ (carry u (L - (i + 1))) ≤ 1 ∧ (carry v (L - (i + 1))) ≤ 1 ∧ (carry r (L - (i + 1))) ≤ 1 ∧
  1 = ((u i) + (carry u (L - (i + 1)))) / 10 ∧
  0 = ((v i) + (carry v (L - (i + 1)))) / 10 ∧
  1 = ((r i) + (carry r (L - (i + 1)))) / 10 ∧
  (v i) + 10 * ((u i) / 10 + 1) = 2 * (u i) + (carry u (L - (i + 1))) ∧
  (r i) + 10 * (((v i) + 1) / 10) = 2 * (v i) + 1 + (carry v (L - (i + 1))) ∧
  (nextColumns r L i) + 10 * ((r i) / 10 + 1) = 2 * (r i) + (carry r (L - (i + 1)))) ∧
     (((u i) = 12 ∧ (v i) = 4 ∧ (r i) = 9 ∧ (carry u (i + 1)) = 1 ∧ (carry v (i + 1)) = 0 ∧ (carry r (i + 1)) = 0 ∧
    (carry u (L - (i + 1))) = 0 ∧ (carry v (L - (i + 1))) = 0 ∧ (carry r (L - (i + 1))) = 1) ∨
  ((u i) = 13 ∧ (v i) = 6 ∧ (r i) = 14 ∧ (carry u (i + 1)) = 1 ∧ (carry v (i + 1)) = 0 ∧ (carry r (i + 1)) = 1 ∧
    (carry u (L - (i + 1))) = 0 ∧ (carry v (L - (i + 1))) = 1 ∧ (carry r (L - (i + 1))) = 1) ∨
  ((u i) = 14 ∧ (v i) = 9 ∧ (r i) = 9 ∧ (carry u (i + 1)) = 1 ∧ (carry v (i + 1)) = 1 ∧ (carry r (i + 1)) = 0 ∧
    (carry u (L - (i + 1))) = 1 ∧ (carry v (L - (i + 1))) = 0 ∧ (carry r (L - (i + 1))) = 1))) := by
  exact neutral_flat_output_nine_exit u L i hu hi hcU hcV hcR hState hExit hNine

#print axioms fourth_nine_exit_low_profile
#print axioms neutral_flat_nonnine_next
#print axioms neutral_flat_output_nine_exit
