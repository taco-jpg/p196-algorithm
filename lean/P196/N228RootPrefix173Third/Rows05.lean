import P196.N228RootPrefix173Third.Tables

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem third_pair_checked_row05 : ∀ d : Fin 19,
    5 ∈ rejectedThirds → (5,d.val) ∈ rejectedPairs := by
  decide +kernel

theorem pair_partition_checked_row05 : ∀ d : Fin 19,
    5 ≠ 0 → (5,d.val) ∉ allowedPairs →
    (5,d.val) ∈ rejectedPairs := by
  decide +kernel

#print axioms third_pair_checked_row05
#print axioms pair_partition_checked_row05
end N228RootPrefix173Third
