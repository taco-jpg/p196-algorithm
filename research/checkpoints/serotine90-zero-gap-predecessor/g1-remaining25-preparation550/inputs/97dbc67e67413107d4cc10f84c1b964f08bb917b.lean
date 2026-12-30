import P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hP : TenElevenFifthResult u L 10 1) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 10 1 ∧
    u 4 = 9 ∧ v 4 = 0 ∧ r 4 = 0 ∧
    carry u (L - 5) = 1 ∧ carry v (L - 5) = 0 ∧ carry r (L - 5) = 0 := by
  exact P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical.physical_ten_one_fifth_ports u L hu hcU hcV hP

#print axioms P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical.physical_ten_one_fifth_ports

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : TenElevenFifthResult u L 10 1) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    TenElevenFifthResult u L 10 1 ∧
    (u 5 = 9 ∨ u 5 = 10 ∨ u 5 = 11) ∧
    v 5 ≤ 4 ∧ r 5 ≤ 9 ∧
    (u 5 + 1) / 10 = 1 ∧ v 5 / 10 = 0 ∧ r 5 / 10 = 0 ∧
    v 5 + 20 = 2 * u 5 + 1 + carry u (L - 6) ∧
    r 5 = 2 * v 5 + carry v (L - 6) ∧
    g 5 = 2 * r 5 + carry r (L - 6) ∧
    g 5 + 76 = 8 * u 5 + 4 * carry u (L - 6) +
      2 * carry v (L - 6) + carry r (L - 6) ∧ g 5 ≤ 18 := by
  exact P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical.physical_ten_one_sixth_range u L hu hL hcU hcV hcR hP

#print axioms P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical.physical_ten_one_sixth_range

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hu : Admissible L u)
    (hJ : 6 ≤ J)
    (hHistory : AncestorHistory s q u J K L)
    (hPrior : TenElevenAncestorFifth s q u J K)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hFifth : TenElevenFifthResult u L 10 1)
    (hLower : s 4 ≤ s 5 + 10) (hUpper : s 5 ≤ s 4 + 1) :
    AncestorHistory s q u J K L ∧
    TenElevenAncestorFifth s q u J K ∧
    TenElevenFifthResult u L 10 1 ∧
    q 4 = 6 ∧ s 4 = 12 ∧ carry q (K - 4) = 0 ∧
    carry s (J - 5) = 1 ∧ carry q 5 = 0 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧
    ((u 5 = 9 ∧ q 5 = 3 ∧ s 5 = 11 ∧ carry s (J - 6) = 0) ∨
     (u 5 = 10 ∧ q 5 = 4 ∧ s 5 = 11 ∧ carry s (J - 6) = 1) ∨
     (u 5 = 11 ∧ q 5 = 5 ∧ s 5 = 12 ∧ carry s (J - 6) = 0)) := by
  exact P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical.physical_ten_one_ancestor_sixth s q u J K L hs hq hu hJ hHistory hPrior hcU hcV hcR hFifth hLower hUpper

#print axioms P196.Direct196Nongrowth.Earlier000TenFourthOnePhysical.physical_ten_one_ancestor_sixth

