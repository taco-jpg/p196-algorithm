import P196.N228RootPrefix173Third.Tables

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem third_pair_checked_row10 : ∀ d : Fin 19,
    10 ∈ rejectedThirds → (10,d.val) ∈ rejectedPairs := by
  decide +kernel

theorem pair_partition_checked_row10 : ∀ d : Fin 19,
    10 ≠ 0 → (10,d.val) ∉ allowedPairs →
    (10,d.val) ∈ rejectedPairs := by
  decide +kernel

#print axioms third_pair_checked_row10
#print axioms pair_partition_checked_row10
end N228RootPrefix173Third
