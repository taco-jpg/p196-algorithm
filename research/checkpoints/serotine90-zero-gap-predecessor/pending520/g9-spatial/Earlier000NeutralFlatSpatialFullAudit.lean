import P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (i) = 0 ∧ carry v (i) = 1 ∧ carry r (i) = 0 ∧
  carry (u) ((L) - (i)) = 1 ∧ carry v ((L) - (i)) = 0 ∧ carry r ((L) - (i)) = 1)) :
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
  (nextColumns r L i) + 10 * ((r i) / 10 + 1) = 2 * (r i) + (carry r (L - (i + 1))))) := by
  exact neutral_flat_profile u L i hu hi hcU hcV hcR hState

example
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (i) = 0 ∧ carry v (i) = 1 ∧ carry r (i) = 0 ∧
  carry (u) ((L) - (i)) = 1 ∧ carry v ((L) - (i)) = 0 ∧ carry r ((L) - (i)) = 1)) (hNine : u i = 9) :
    (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (i) = 0 ∧ carry v (i) = 1 ∧ carry r (i) = 0 ∧
  carry (u) ((L) - (i)) = 1 ∧ carry v ((L) - (i)) = 0 ∧ carry r ((L) - (i)) = 1) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     v i = 9 ∧ r i = 9 ∧ nextColumns r L i = 9 ∧
       (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (i + 1) = 0 ∧ carry v (i + 1) = 1 ∧ carry r (i + 1) = 0 ∧
  carry (u) ((L) - (i + 1)) = 1 ∧ carry v ((L) - (i + 1)) = 0 ∧ carry r ((L) - (i + 1)) = 1)) := by
  exact neutral_flat_nine_step u L i hu hi hcU hcV hcR hState hNine

example
    (u : Nat → Nat) (L start n : Nat) (hu : Admissible L u)
    (hEnd : start + n ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (start) = 0 ∧ carry v (start) = 1 ∧ carry r (start) = 0 ∧
  carry (u) ((L) - (start)) = 1 ∧ carry v ((L) - (start)) = 0 ∧ carry r ((L) - (start)) = 1))
    (hNine : ∀ i, start ≤ i → i < start + n → u i = 9) :
    (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (start + n) = 0 ∧ carry v (start + n) = 1 ∧ carry r (start + n) = 0 ∧
  carry (u) ((L) - (start + n)) = 1 ∧ carry v ((L) - (start + n)) = 0 ∧ carry r ((L) - (start + n)) = 1) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     ∀ i, start ≤ i → i < start + n →
       v i = 9 ∧ r i = 9 ∧ nextColumns r L i = 9) := by
  exact neutral_flat_nine_run u L start n hu hEnd hcU hcV hcR hState hNine

example
    (u : Nat → Nat) (L start : Nat) (hu : Admissible L u)
    (hStart : start < L) (hHead : u 0 ≠ 9)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (start) = 0 ∧ carry v (start) = 1 ∧ carry r (start) = 0 ∧
  carry (u) ((L) - (start)) = 1 ∧ carry v ((L) - (start)) = 0 ∧ carry r ((L) - (start)) = 1)) :
    (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (start) = 0 ∧ carry v (start) = 1 ∧ carry r (start) = 0 ∧
  carry (u) ((L) - (start)) = 1 ∧ carry v ((L) - (start)) = 0 ∧ carry r ((L) - (start)) = 1) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, start ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, start ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ nextColumns r L i = 9) ∧
       (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  carry (u) (j) = 0 ∧ carry v (j) = 1 ∧ carry r (j) = 0 ∧
  carry (u) ((L) - (j)) = 1 ∧ carry v ((L) - (j)) = 0 ∧ carry r ((L) - (j)) = 1) ∧
       ((u j) ≤ 18 ∧ (carry u (L - (j + 1))) ≤ 1 ∧ (carry v (L - (j + 1))) ≤ 1 ∧ (carry r (L - (j + 1))) ≤ 1 ∧
  1 = ((u j) + (carry u (L - (j + 1)))) / 10 ∧
  0 = ((v j) + (carry v (L - (j + 1)))) / 10 ∧
  1 = ((r j) + (carry r (L - (j + 1)))) / 10 ∧
  (v j) + 10 * ((u j) / 10 + 1) = 2 * (u j) + (carry u (L - (j + 1))) ∧
  (r j) + 10 * (((v j) + 1) / 10) = 2 * (v j) + 1 + (carry v (L - (j + 1))) ∧
  (nextColumns r L j) + 10 * ((r j) / 10 + 1) = 2 * (r j) + (carry r (L - (j + 1)))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14)) := by
  exact neutral_flat_first_non_nine u L start hu hStart hHead hcU hcV hcR hState

#print axioms neutral_flat_profile
#print axioms neutral_flat_nine_step
#print axioms neutral_flat_nine_run
#print axioms neutral_flat_first_non_nine
