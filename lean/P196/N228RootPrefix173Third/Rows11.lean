import P196.N228RootPrefix173Third.Tables

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem third_pair_checked_row11 : ∀ d : Fin 19,
    11 ∈ rejectedThirds → (11,d.val) ∈ rejectedPairs := by
  decide +kernel

theorem pair_partition_checked_row11 : ∀ d : Fin 19,
    11 ≠ 0 → (11,d.val) ∉ allowedPairs →
    (11,d.val) ∈ rejectedPairs := by
  decide +kernel

#print axioms third_pair_checked_row11
#print axioms pair_partition_checked_row11
end N228RootPrefix173Third
