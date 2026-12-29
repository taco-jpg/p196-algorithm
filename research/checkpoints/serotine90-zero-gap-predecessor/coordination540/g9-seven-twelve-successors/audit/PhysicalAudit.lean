import P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorPhysical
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
    (hB6 : b 6 = 6 + 9 * carry b (H - 6))
    (hBL7 : carry b 7 = carry b (H - 6))
    (hS6 : s 6 = 15) (hSB7 : carry s (J - 7) = 1)
    (hQ6 : q 6 = 12) (hQL7 : carry q 7 = 1)
    (hQB6 : carry q (K - 6) = 1)
    (hU6 : u 6 = 7)
    (hV6 : nextColumns u L 6 = 14)
    (hUB7 : carry u (L - 7) = 0)
    (hVB7 : carry (nextColumns u L) (L - 7) = 0)
    (hRB7 : carry (nextColumns (nextColumns u L) L) (L - 7) = 0) :
    NineSevenTwelveSuccessorPorts b s q u H J K L := by
  exact physical_seven_twelve_fifteen_successors b s q u H J K L hb hs hq hu hH hJH hHistory hB0 hcB hcU hcV hBS hB6 hBL7 hS6 hSB7 hQ6 hQL7 hQB6 hU6 hV6 hUB7 hVB7 hRB7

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
    (hB6 : b 6 = 6 + 9 * carry b (H - 6))
    (hBL7 : carry b 7 = carry b (H - 6))
    (hS6 : s 6 = 15) (hSB7 : carry s (J - 7) = 1)
    (hQ6 : q 6 = 12) (hQL7 : carry q 7 = 1)
    (hQB6 : carry q (K - 6) = 1)
    (hU6 : u 6 = 7)
    (hV6 : nextColumns u L 6 = 14)
    (hUB7 : carry u (L - 7) = 0)
    (hVB7 : carry (nextColumns u L) (L - 7) = 0)
    (hRB7 : carry (nextColumns (nextColumns u L) L) (L - 7) = 0) :
    (fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  (fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) b s q u H J K L := by
  exact physical_seven_twelve_fifteen_successors b s q u H J K L hb hs hq hu hH hJH hHistory hB0 hcB hcU hcV hBS hB6 hBL7 hS6 hSB7 hQ6 hQL7 hQB6 hU6 hV6 hUB7 hVB7 hRB7

#print axioms P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorPhysical.physical_seven_twelve_fifteen_successors
