import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source19_12 : List (List Nat) := [[10,16,9],[10,16,10],[10,16,11],[10,16,12],[10,16,13],[10,16,14],[10,16,15],[10,16,16],[10,16,17],[10,16,18],[10,17,9]]

def indices19_12 : List (Nat × Nat) := [(341,342),(343,344),(345,346),(347,348),(349,350),(351,352),(353,354),(355,356),(357,358),(359,360),(361,362)]

theorem checked19_12 : stepCheck (tableFrame 19) source19_12 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20
    source19_12 indices19_12 (by decide +kernel)

#print axioms checked19_12

end N228RootPrefix818
