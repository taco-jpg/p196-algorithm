import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source11_0 : List (List Nat) := [[6,0,0],[6,0,1],[6,0,2],[6,0,3],[6,0,4],[6,0,5],[6,0,6],[6,0,7],[6,0,8],[6,0,9],[6,0,10],[6,1,9],[6,1,10],[6,1,11],[6,2,2],[6,2,3],[6,2,4],[6,2,5],[6,2,6],[6,2,7],[6,2,8],[6,2,9],[6,2,10],[6,2,11],[6,2,12],[7,1,0],[7,1,1],[7,1,2],[7,1,3],[7,1,4],[7,2,0],[7,2,1]]

def indices11_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked11_0 : stepCheck (tableFrame 11) source11_0 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12
    source11_0 indices11_0 (by decide +kernel)

#print axioms checked11_0

def source11_1 : List (List Nat) := [[7,2,2],[7,2,3],[7,2,4],[7,2,5],[7,2,6],[7,2,7],[7,2,8],[7,2,9],[7,2,10],[7,2,11],[7,3,1],[7,3,2],[7,3,3],[7,3,4],[7,3,5],[7,3,6],[7,3,7],[7,3,8],[7,3,9],[7,3,10],[7,3,11],[7,4,2],[7,4,3],[7,4,4],[7,4,5],[7,4,6],[7,4,7],[7,4,8],[7,4,9],[7,4,10],[7,4,11],[7,4,12]]

def indices11_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked11_1 : stepCheck (tableFrame 11) source11_1 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12
    source11_1 indices11_1 (by decide +kernel)

#print axioms checked11_1

def source11_2 : List (List Nat) := [[7,4,13],[7,5,3],[7,5,4],[7,5,5],[7,5,6],[7,5,7],[7,5,8],[7,5,9],[7,5,10],[7,5,11],[7,5,12],[7,5,13],[7,6,4],[7,6,5],[7,6,6],[7,6,7],[7,6,8],[7,6,9],[7,6,10],[7,6,11],[7,6,12],[7,6,13],[7,6,14],[7,6,15],[7,7,6],[7,7,7],[7,7,8],[7,7,9],[7,7,10],[7,7,11],[7,7,12],[7,7,13]]

def indices11_2 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked11_2 : stepCheck (tableFrame 11) source11_2 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12
    source11_2 indices11_2 (by decide +kernel)

#print axioms checked11_2

def source11_3 : List (List Nat) := [[7,7,14],[7,7,15],[7,7,16],[7,8,6],[7,8,7],[7,8,8],[7,8,9],[7,8,10],[7,8,11],[7,8,12],[7,8,13],[7,8,14],[7,8,15],[7,8,16],[7,8,17],[7,9,8],[7,9,9],[7,9,10],[7,9,11],[7,9,12],[7,9,13],[7,9,14],[7,9,15],[7,9,16],[7,9,17],[7,9,18],[7,10,8],[7,10,9],[7,10,10],[7,10,11],[7,10,12],[7,10,13]]

def indices11_3 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked11_3 : stepCheck (tableFrame 11) source11_3 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12
    source11_3 indices11_3 (by decide +kernel)

#print axioms checked11_3

end N228RootPrefix818
