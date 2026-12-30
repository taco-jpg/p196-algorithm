import P196.N76LiteralBridge.BandGaps

namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

example (Q : Nat → List Nat) (h : First228 Q)
    (cut : Nat → Nat) (W D : Nat) (hc : Overlap cut W D) (hw : 11*D+23 < 7*W)
    (dense : ∀ t, ∃ d, 0 < d ∧ d ≤ D ∧ Observed Q cut W (t+d))
    (s n k : Nat) (hs : AtCut Q cut W s k) (hz : Observed Q cut W (s+n)) :
    AtCut Q cut W (s+n) k := rotation_transport Q h cut W D hc hw dense s n k hs hz

example (Q : Nat → List Nat) (h : First228 Q)
    (cut : Nat → Nat) (W D : Nat) (hc : Overlap cut W D) (hw : 11*D+23 < 7*W)
    (closed : ∀ t, cut (t+228)=cut t) :
    ∃ t, ∀ d, 0 < d → d ≤ D → ¬ Observed Q cut W (t+d) := moving_cut_gap Q h cut W D hc hw closed

example (Q : Nat → List Nat) (h : First228 Q)
    (B W D : Nat) (hw : 11*D+23 < 7*W) :
    ∃ t, ∀ d, 0 < d → d ≤ D → ¬ Observed Q (fun _ => B) W (t+d) := fixed_cut_gap Q h B W D hw

example (Q : Nat → List Nat) (h : First228 Q) (B : Nat) :
    ∃ t, ∀ d, 0 < d → d ≤ 8 → ¬ Observed Q (fun _ => B) 16 (t+d) := two_tile_gap Q h B

example (Q : Nat → List Nat) (h : First228 Q) (B : Nat) :
    ∃ t, ∀ d, 0 < d → d ≤ 38 → ¬ Observed Q (fun _ => B) 64 (t+d) := eight_tile_gap Q h B

#print axioms rotation_transport
#print axioms moving_cut_gap
#print axioms fixed_cut_gap
#print axioms two_tile_gap
#print axioms eight_tile_gap
end N76LiteralBridge.FlatComplete
