import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source22_0 : List (List Nat) := [[0,0],[0,2],[0,3],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[0,11],[0,12],[0,13],[0,15],[0,16],[0,17],[1,0],[1,1],[1,9],[2,11],[2,12],[2,13],[2,14],[2,15],[2,16],[2,18],[3,0],[3,1],[3,2],[3,3],[3,9],[4,4]]

def indices22_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked22_0 : stepCheck (tableFrame 22) source22_0 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23
    source22_0 indices22_0 (by decide +kernel)

#print axioms checked22_0

def source22_1 : List (List Nat) := [[4,6],[4,7],[4,8],[4,9],[4,10],[4,11],[4,12],[4,13],[4,14],[4,15],[4,16],[4,17],[4,18],[5,0],[5,1],[5,3],[5,4],[5,5],[5,9]]

def indices22_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked22_1 : stepCheck (tableFrame 22) source22_1 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23
    source22_1 indices22_1 (by decide +kernel)

#print axioms checked22_1

end N228RootPrefix818
