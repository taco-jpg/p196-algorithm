import P196.N76LiteralBridge.BandLink

namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example (Q : Nat → List Nat) (cut : Nat → Nat) (W s : Nat) :
    Observed Q cut W s ↔ ∃ k, AtCut Q cut W s k := observed_iff Q cut W s

example (Q : Nat → List Nat) (h : First228 Q)
    (cut : Nat → Nat) (W D : Nat) (hc : Overlap cut W D) (hw : 11*D+23 < 7*W)
    (s n k : Nat) (hn : n ≤ D) (hs : AtCut Q cut W s k) (hz : Observed Q cut W (s+n)) :
    AtCut Q cut W (s+n) k := visible_link Q h cut W D hc hw s n k hn hs hz

#print axioms observed_iff
#print axioms visible_link
end N76LiteralBridge.FlatComplete
