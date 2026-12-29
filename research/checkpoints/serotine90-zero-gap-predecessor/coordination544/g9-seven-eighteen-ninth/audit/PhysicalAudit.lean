import P196.Direct196Nongrowth.Earlier000NineSevenEighteenNinthPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorPhysical
open P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

open P196.Direct196Nongrowth.Earlier000NineSevenEighteenNinthPhysical

example
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hJH : J = H + 1) (hHistory : AncestorHistory s q u J K L)
    (hcB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hPorts : NineSevenTwelveSuccessorPorts b s q u H J K L) :
    (NineSevenTwelveSuccessorPorts b s q u H J K L ∧
      (s 7 = 14 → SevenFourteenEighthPorts b s q u H J K)) ∧
    (s 7 = 14 → s 8 = 18 → SevenEighteenNinthPorts b s q H) := by
  exact physical_seven_eighteen_ninth_ports b s q u H J K L hb hs hq hu hJH hHistory hcB hBS hPorts

example
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hJH : J = H + 1) (hHistory : (fun (s q u : Nat → Nat) (J K L : Nat) =>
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
    (hcB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hPorts : ((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  ((fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8))) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) b s q u H J K L)) :
    (((fun (b s q u : Nat → Nat) (H J K L : Nat) =>
let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  ((fun (q s z e : Nat) =>
(q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)) (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8))) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)) b s q u H J K L) ∧
      (s 7 = 14 → ((fun (b s q u : Nat → Nat) (H J K : Nat) =>
u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 9 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)) b s q u H J K))) ∧
    (s 7 = 14 → s 8 = 18 → ((fun (b s q : Nat → Nat) (H : Nat) =>
10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9) b s q H)) := by
  exact physical_seven_eighteen_ninth_ports b s q u H J K L hb hs hq hu hJH hHistory hcB hBS hPorts

#print axioms physical_seven_eighteen_ninth_ports
