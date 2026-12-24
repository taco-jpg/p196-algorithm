import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source9_0 : List (List Nat) := [[7,9,9],[7,9,11],[7,9,12],[7,9,13],[7,9,14],[7,9,15],[7,9,16],[7,9,17],[7,9,18],[7,15,6],[7,15,7],[7,15,8],[7,15,9],[7,15,10],[7,15,11],[7,15,12],[7,15,13],[7,15,14],[7,15,15],[7,16,6],[7,16,7],[7,16,8],[7,16,9],[7,16,10],[7,16,11],[7,16,12],[7,16,13],[7,16,14],[7,16,15],[7,16,16],[7,17,8],[7,17,9]]

def indices9_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked9_0 : stepCheck (tableFrame 9) source9_0 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_0 indices9_0 (by decide +kernel)

#print axioms checked9_0

def source9_1 : List (List Nat) := [[7,17,10],[7,17,11],[7,17,12],[7,17,13],[7,17,14],[7,17,15],[7,17,16],[7,17,17],[7,18,8],[7,18,9],[7,18,10],[7,18,11],[7,18,12],[7,18,13],[7,18,14],[7,18,15],[7,18,16],[7,18,17],[7,18,18],[8,0,0],[8,0,1],[8,0,2],[8,0,3],[8,0,4],[8,0,5],[8,0,6],[8,0,7],[8,0,8],[8,0,9],[8,1,0],[8,1,1],[8,1,2]]

def indices9_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked9_1 : stepCheck (tableFrame 9) source9_1 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_1 indices9_1 (by decide +kernel)

#print axioms checked9_1

def source9_2 : List (List Nat) := [[8,1,3],[8,1,4],[8,1,5],[8,1,6],[8,1,7],[8,1,8],[8,1,9],[8,1,10],[8,2,1],[8,2,2],[8,2,3],[8,2,4],[8,2,5],[8,2,6],[8,2,7],[8,2,8],[8,2,9],[8,2,10],[8,2,11],[8,3,2],[8,3,3],[8,3,4],[8,3,5],[8,3,6],[8,3,7],[8,3,8],[8,3,9],[8,3,10],[8,3,11],[8,3,12],[8,4,3],[8,4,4]]

def indices9_2 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked9_2 : stepCheck (tableFrame 9) source9_2 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_2 indices9_2 (by decide +kernel)

#print axioms checked9_2

def source9_3 : List (List Nat) := [[8,4,5],[8,4,6],[8,4,7],[8,4,8],[8,4,9],[8,4,10],[8,4,11],[8,4,12],[8,4,13],[8,5,4],[8,5,5],[8,5,6],[8,5,7],[8,5,8],[8,5,9],[8,5,10],[8,5,11],[8,5,12],[8,5,13],[8,5,14],[9,0,9],[9,0,11],[9,0,12],[9,0,13],[9,0,14],[9,0,15],[9,0,16],[9,0,17],[9,0,18],[9,1,0],[9,1,1],[9,1,2]]

def indices9_3 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked9_3 : stepCheck (tableFrame 9) source9_3 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10
    source9_3 indices9_3 (by decide +kernel)

#print axioms checked9_3

end N228RootPrefix818
