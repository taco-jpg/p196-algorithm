import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source19_0 : List (List Nat) := [[5,1,9],[5,1,10],[5,1,11],[5,1,12],[5,1,13],[5,2,0],[5,3,0],[5,3,1],[5,3,2],[5,3,3],[5,3,4],[5,3,5],[5,3,6],[5,3,7],[5,3,8],[5,3,9],[5,3,10],[5,4,1],[5,4,2],[5,4,3],[5,4,4],[5,4,5],[5,4,6],[5,4,7],[5,5,2],[5,5,3],[5,5,4],[5,5,5],[5,5,6],[5,5,7],[5,5,8],[5,5,9]]

def indices19_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked19_0 : stepCheck (tableFrame 19) source19_0 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20
    source19_0 indices19_0 (by decide +kernel)

#print axioms checked19_0

def source19_1 : List (List Nat) := [[5,5,10],[5,5,11],[5,5,12],[5,6,3],[5,6,4],[5,6,5],[5,6,6],[5,6,7],[5,6,8],[5,6,9],[5,6,10],[5,6,11],[5,7,4],[5,7,5],[5,7,6],[5,7,7],[5,7,8],[5,7,9],[5,7,10],[5,7,11],[5,7,12],[5,7,13],[5,7,14],[5,8,5],[5,8,6],[5,8,7],[5,8,8],[5,8,9],[5,8,10],[5,8,11],[5,8,12],[5,8,13]]

def indices19_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked19_1 : stepCheck (tableFrame 19) source19_1 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20
    source19_1 indices19_1 (by decide +kernel)

#print axioms checked19_1

def source19_2 : List (List Nat) := [[5,8,14],[5,8,15],[5,8,16],[5,9,7],[5,9,8],[5,9,16],[5,9,17],[5,10,9],[5,10,10],[5,10,11],[5,10,12],[5,10,13],[5,10,14],[5,10,15],[5,10,16],[5,10,17],[5,10,18],[6,6,4],[6,6,5],[6,6,6],[6,6,7],[6,6,8],[6,6,9],[6,6,10],[6,6,11],[6,6,12],[6,6,13],[6,7,5],[6,7,6],[6,7,7],[6,7,8],[6,7,9]]

def indices19_2 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked19_2 : stepCheck (tableFrame 19) source19_2 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20
    source19_2 indices19_2 (by decide +kernel)

#print axioms checked19_2

def source19_3 : List (List Nat) := [[6,7,10],[6,7,11],[6,7,12],[6,7,13],[6,7,14],[6,8,5],[7,13,10],[7,13,11],[7,13,12],[7,13,13],[7,13,14],[7,13,15],[7,13,16],[7,13,17],[7,13,18],[8,4,9],[8,4,10],[8,4,11],[8,4,12],[8,4,13],[8,4,14],[8,4,15],[8,4,16],[8,4,17],[8,4,18],[8,5,0],[8,5,1],[8,5,2],[8,5,4],[8,5,5],[8,5,6],[8,5,7]]

def indices19_3 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked19_3 : stepCheck (tableFrame 19) source19_3 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20
    source19_3 indices19_3 (by decide +kernel)

#print axioms checked19_3

end N228RootPrefix818
