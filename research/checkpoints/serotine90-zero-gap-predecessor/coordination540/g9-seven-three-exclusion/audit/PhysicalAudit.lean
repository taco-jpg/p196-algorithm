import P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 8 ≤ H) (hJH : J = H + 1)
    (hHistory : AncestorHistory s q u J K L)
    (hB0 : b 0 = 14) (hcB : carry b H = 1)
    (hcU : carry u L = 0) (hcV : carry (nextColumns u L) L = 0)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hB6 : b 6 = 2 + 9 * carry b (H - 6))
    (hBL7 : carry b 7 = carry b (H - 6))
    (hS6 : s 6 = 11) (hSB7 : carry s (J - 7) = 0)
    (hQ6 : q 6 = 3) (hQL7 : carry q 7 = 0)
    (hQB6 : carry q (K - 6) = 0)
    (hU6 : u 6 = 7)
    (hV6 : nextColumns u L 6 = 14)
    (hUB7 : carry u (L - 7) = 0)
    (hVB7 : carry (nextColumns u L) (L - 7) = 0)
    (hRB7 : carry (nextColumns (nextColumns u L) L) (L - 7) = 0) :
    False := by
  exact physical_seven_three_eleven_impossible b s q u H J K L hb hs hq hu hH hJH hHistory hB0 hcB hcU hcV hBS hB6 hBL7 hS6 hSB7 hQ6 hQL7 hQB6 hU6 hV6 hUB7 hVB7 hRB7

example
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 8 ≤ H) (hJH : J = H + 1)
    (hHistory : (fun (s q u : Nat → Nat) (J K L : Nat) =>
3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (fun (q : Nat → Nat) (K : Nat) =>
carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) q K ∧ (fun (s : Nat → Nat) (J : Nat) =>
carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1) s J) s q u J K L)
    (hB0 : b 0 = 14) (hcB : carry b H = 1)
    (hcU : carry u L = 0) (hcV : carry (nextColumns u L) L = 0)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hB6 : b 6 = 2 + 9 * carry b (H - 6))
    (hBL7 : carry b 7 = carry b (H - 6))
    (hS6 : s 6 = 11) (hSB7 : carry s (J - 7) = 0)
    (hQ6 : q 6 = 3) (hQL7 : carry q 7 = 0)
    (hQB6 : carry q (K - 6) = 0)
    (hU6 : u 6 = 7)
    (hV6 : nextColumns u L 6 = 14)
    (hUB7 : carry u (L - 7) = 0)
    (hVB7 : carry (nextColumns u L) (L - 7) = 0)
    (hRB7 : carry (nextColumns (nextColumns u L) L) (L - 7) = 0) :
    False := by
  exact physical_seven_three_eleven_impossible b s q u H J K L hb hs hq hu hH hJH hHistory hB0 hcB hcU hcV hBS hB6 hBL7 hS6 hSB7 hQ6 hQL7 hQB6 hU6 hV6 hUB7 hVB7 hRB7

#print axioms P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthPhysical.physical_seven_three_eleven_impossible
