import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source0_0 : List (List Nat) := [[8,18,0],[8,18,1],[8,18,2],[8,18,3],[8,18,4],[8,18,5],[8,18,6],[8,18,7],[8,18,8],[8,18,9],[8,18,10],[8,18,11],[8,18,12],[8,18,13],[8,18,14],[8,18,15],[8,18,16],[8,18,17],[8,18,18]]

def indices0_0 : List (Nat × Nat) := [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)]

theorem checked0_0 : stepCheck (tableFrame 0) source0_0 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1
    source0_0 indices0_0 (by decide +kernel)

#print axioms checked0_0

end N228RootPrefix818
