import P196.Direct196Nongrowth.Earlier000NineThirteenFifteenGlobalPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalNineFourSixthPorts
open P196.Direct196Nongrowth.Earlier000NineUpperNinthScalar
open P196.Direct196Nongrowth.Earlier000NineUpperNinthPhysical
open P196.Direct196Nongrowth.Earlier000NineThirteenFifteenGlobalPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (q u g : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hg : Admissible L g)
    (hLK : L = K + 1) (hL : 12 ≤ L)
    (hQU : ∀ i, i < L → nextColumns q K i = u i)
    (hcQ : carry q K = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hcG : carry g L = 1)
    (hcE : carry (nextColumns g L) (L + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g L) (L + 1)) (L + 1) = 0)
    (hRG : ∀ i, i < L →
      nextColumns (nextColumns (nextColumns u L) L) L i = g i)
    (hTerminal : NineFourSixthPorts g L)
    (hG6 : g 6 = 9)
    (hR7 : nextColumns (nextColumns u L) L 7 = 9)
    (hRB8 : carry (nextColumns (nextColumns u L) L) (L - 8) = 0)
    (hUpper : NineUpperNinthPorts u L)
    (hQ8 : q 8 = 8) (hQ9 : q 9 = 11) (hU9 : u 9 = 10)
    (hLow : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns g L) (L + 1)) (L + 1) i ≤ 9) :
    False := by
  exact physical_nine_maximum_terminal_impossible q u g K L hq hu hg hLK hL hQU hcQ hcU hcV hcR hcG hcE hcB hRG hTerminal hG6 hR7 hRB8 hUpper hQ8 hQ9 hU9 hLow

example
    (q u g : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hg : Admissible L g)
    (hLK : L = K + 1) (hL : 12 ≤ L)
    (hQU : ∀ i, i < L → nextColumns q K i = u i)
    (hcQ : carry q K = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hcG : carry g L = 1)
    (hcE : carry (nextColumns g L) (L + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g L) (L + 1)) (L + 1) = 0)
    (hRG : ∀ i, i < L →
      nextColumns (nextColumns (nextColumns u L) L) L i = g i)
    (hTerminal : (let e := nextColumns (g) (L)
  let b := nextColumns e ((L) + 1)
  (g) 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry (g) 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry (g) 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry (g) ((L) - 4) = 0 ∧
  carry e ((L) - 3) = 1 ∧ carry b ((L) - 3) = 1 ∧
  carry e ((L) - 4) = 1 ∧ carry b ((L) - 4) = 1 ∧
  carry (g) ((L) - 5) = 1 ∧ carry (g) ((L) - 6) = 1 ∧
  carry e ((L) - 5) = 0 ∧ carry b ((L) - 5) = 1))
    (hG6 : g 6 = 9)
    (hR7 : nextColumns (nextColumns u L) L 7 = 9)
    (hRB8 : carry (nextColumns (nextColumns u L) L) (L - 8) = 0)
    (hUpper : (let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ (let v := nextColumns u L
  let r := nextColumns v L
  carry u 9 = 0 ∧ carry v 9 = 1 ∧
  carry u (L - 9) = 1 ∧ carry v (L - 9) = 0 ∧ carry r (L - 9) = 0) ∧
  (((u 9) = 9 ∨ (u 9) = 10 ∨ (u 9) = 11 ∨ (u 9) = 12 ∨ (u 9) = 14) ∧
  (((u 9) = 9 ∧ (v 9) = 9 ∧ (r 9) = 9 ∧ (carry u (L - 10)) = 1 ∧ (carry v (L - 10)) = 0 ∧ (carry r (L - 10)) = 0) ∨
   (10 ≤ (u 9) ∧ (u 9) ≤ 12 ∧ (v 9) + 20 = 2 * (u 9) + (carry u (L - 10)) ∧
     (r 9) = 2 * (v 9) + 1 + (carry v (L - 10)) ∧ (v 9) ≤ 4 ∧ (r 9) + (carry r (L - 10)) ≤ 9) ∨
   ((u 9) = 14 ∧ (v 9) = 9 ∧ (r 9) = 9 ∧ (carry u (L - 10)) = 1 ∧ (carry v (L - 10)) = 0 ∧ (carry r (L - 10)) = 0)))))
    (hQ8 : q 8 = 8) (hQ9 : q 9 = 11) (hU9 : u 9 = 10)
    (hLow : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns g L) (L + 1)) (L + 1) i ≤ 9) :
    False := by
  exact physical_nine_maximum_terminal_impossible q u g K L hq hu hg hLK hL hQU hcQ hcU hcV hcR hcG hcE hcB hRG hTerminal hG6 hR7 hRB8 hUpper hQ8 hQ9 hU9 hLow

#print axioms P196.Direct196Nongrowth.Earlier000NineThirteenFifteenGlobalPhysical.physical_nine_maximum_terminal_impossible

example
    (q u g : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hg : Admissible L g)
    (hLK : L = K + 1) (hL : 12 ≤ L)
    (hQU : ∀ i, i < L → nextColumns q K i = u i)
    (hcQ : carry q K = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hcG : carry g L = 1)
    (hcE : carry (nextColumns g L) (L + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g L) (L + 1)) (L + 1) = 0)
    (hRG : ∀ i, i < L →
      nextColumns (nextColumns (nextColumns u L) L) L i = g i)
    (hTerminal : NineFourSixthPorts g L)
    (hG6 : g 6 = 9)
    (hR7 : nextColumns (nextColumns u L) L 7 = 9)
    (hRB8 : carry (nextColumns (nextColumns u L) L) (L - 8) = 0)
    (hUpper : NineUpperNinthPorts u L)
    (hQ9 : q 9 = 2 ∨ q 9 = 11) (hU9 : u 9 = 10)
    (hLow : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns g L) (L + 1)) (L + 1) i ≤ 9) :
    False := by
  exact physical_nine_ten_terminal_impossible q u g K L hq hu hg hLK hL hQU hcQ hcU hcV hcR hcG hcE hcB hRG hTerminal hG6 hR7 hRB8 hUpper hQ9 hU9 hLow

example
    (q u g : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hg : Admissible L g)
    (hLK : L = K + 1) (hL : 12 ≤ L)
    (hQU : ∀ i, i < L → nextColumns q K i = u i)
    (hcQ : carry q K = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hcG : carry g L = 1)
    (hcE : carry (nextColumns g L) (L + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g L) (L + 1)) (L + 1) = 0)
    (hRG : ∀ i, i < L →
      nextColumns (nextColumns (nextColumns u L) L) L i = g i)
    (hTerminal : (let e := nextColumns (g) (L)
  let b := nextColumns e ((L) + 1)
  (g) 5 = 9 ∧ e 4 = 14 ∧ b 4 = 9 ∧ e 5 = 14 ∧ b 5 = 9 ∧
  carry (g) 5 = 0 ∧ carry e 5 = 1 ∧ carry b 5 = 0 ∧
  carry (g) 6 = 0 ∧ carry e 6 = 1 ∧ carry b 6 = 0 ∧
  carry (g) ((L) - 4) = 0 ∧
  carry e ((L) - 3) = 1 ∧ carry b ((L) - 3) = 1 ∧
  carry e ((L) - 4) = 1 ∧ carry b ((L) - 4) = 1 ∧
  carry (g) ((L) - 5) = 1 ∧ carry (g) ((L) - 6) = 1 ∧
  carry e ((L) - 5) = 0 ∧ carry b ((L) - 5) = 1))
    (hG6 : g 6 = 9)
    (hR7 : nextColumns (nextColumns u L) L 7 = 9)
    (hRB8 : carry (nextColumns (nextColumns u L) L) (L - 8) = 0)
    (hUpper : (let v := nextColumns u L
  let r := nextColumns v L
  u 8 = 9 ∧ v 8 = 9 ∧ r 8 = 9 ∧ (let v := nextColumns u L
  let r := nextColumns v L
  carry u 9 = 0 ∧ carry v 9 = 1 ∧
  carry u (L - 9) = 1 ∧ carry v (L - 9) = 0 ∧ carry r (L - 9) = 0) ∧
  (((u 9) = 9 ∨ (u 9) = 10 ∨ (u 9) = 11 ∨ (u 9) = 12 ∨ (u 9) = 14) ∧
  (((u 9) = 9 ∧ (v 9) = 9 ∧ (r 9) = 9 ∧ (carry u (L - 10)) = 1 ∧ (carry v (L - 10)) = 0 ∧ (carry r (L - 10)) = 0) ∨
   (10 ≤ (u 9) ∧ (u 9) ≤ 12 ∧ (v 9) + 20 = 2 * (u 9) + (carry u (L - 10)) ∧
     (r 9) = 2 * (v 9) + 1 + (carry v (L - 10)) ∧ (v 9) ≤ 4 ∧ (r 9) + (carry r (L - 10)) ≤ 9) ∨
   ((u 9) = 14 ∧ (v 9) = 9 ∧ (r 9) = 9 ∧ (carry u (L - 10)) = 1 ∧ (carry v (L - 10)) = 0 ∧ (carry r (L - 10)) = 0)))))
    (hQ9 : q 9 = 2 ∨ q 9 = 11) (hU9 : u 9 = 10)
    (hLow : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns g L) (L + 1)) (L + 1) i ≤ 9) :
    False := by
  exact physical_nine_ten_terminal_impossible q u g K L hq hu hg hLK hL hQU hcQ hcU hcV hcR hcG hcE hcB hRG hTerminal hG6 hR7 hRB8 hUpper hQ9 hU9 hLow

#print axioms physical_nine_ten_terminal_impossible
