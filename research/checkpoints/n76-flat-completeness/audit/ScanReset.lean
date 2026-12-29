import P196.N76LiteralBridge.ScanReset

namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example : ∀ A c, bounded A → c ≤ 1 → ∀ j, 1 ≤ j → j < A.length →
    ∃ a, a ≤ 1 ∧ (2 ≤ j → ResetAt A (j-2) a) ∧
      (digits A c).getD j 0 = normTwo (A.getD (j-1) 0) (A.getD j 0) a := scan_low

example : ∀ A c, bounded A → c ≤ 1 → ∀ k, k+1 < A.length →
    ∃ a, a ≤ 1 ∧ (k+2 < A.length → ResetAt A (k+2) a) ∧
      (digits A.reverse c).reverse.getD k 0 =
        normTwo (A.getD (k+1) 0) (A.getD k 0) a := scan_high

#print axioms scan_low
#print axioms scan_high
end N76LiteralBridge.FlatComplete
