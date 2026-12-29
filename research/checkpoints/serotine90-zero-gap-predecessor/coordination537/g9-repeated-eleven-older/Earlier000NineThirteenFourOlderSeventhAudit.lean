import P196.Direct196Nongrowth.Earlier000NineThirteenFourOlderSeventh

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineThirteenFourOlderSeventh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (b s : Nat → Nat) (H : Nat) (hb : Admissible H b)
    (hH : 7 ≤ H) (hGrow : carry b H = 1)
    (hMap5 : nextColumns b H 5 = s 5)
    (hMap6 : nextColumns b H 6 = s 6)
    (hB4 : b 4 = 2 + 9 * carry b (H - 4))
    (hLow5 : carry b 5 = carry b (H - 4))
    (hS5 : s 5 = 11) (hS6 : 10 ≤ s 6 ∧ s 6 ≤ 15) :
    NineThirteenFourOlderSeventhPorts b s H := by
  exact physical_repeated_eleven_older_ports b s H hb hH hGrow hMap5 hMap6 hB4 hLow5 hS5 hS6

example
    (b s : Nat → Nat) (H : Nat) (hb : Admissible H b)
    (hH : 7 ≤ H) (hGrow : carry b H = 1)
    (hMap5 : nextColumns b H 5 = s 5)
    (hMap6 : nextColumns b H 6 = s 6)
    (hB4 : b 4 = 2 + 9 * carry b (H - 4))
    (hLow5 : carry b 5 = carry b (H - 4))
    (hS5 : s 5 = 11) (hS6 : 10 ≤ s 6 ∧ s 6 ≤ 15) :
    ((fun (b s : Nat → Nat) (H : Nat) =>
b 5 = 9 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  (carry b (H - 5) = 0 →
    carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∧
  b 6 = (s 6 - 9) + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6)) b s H) := by
  exact physical_repeated_eleven_older_ports b s H hb hH hGrow hMap5 hMap6 hB4 hLow5 hS5 hS6

#print axioms P196.Direct196Nongrowth.Earlier000NineThirteenFourOlderSeventh.physical_repeated_eleven_older_ports
