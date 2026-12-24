import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source13_4 : List (List Nat) := [[6,13,8],[6,13,9],[6,13,10],[6,13,11],[6,13,12],[6,13,13],[6,13,14],[7,5,0],[10,9,1],[10,9,2],[10,9,3],[10,9,4],[10,9,5],[10,9,6],[10,9,7],[10,10,1],[10,10,2],[10,10,8],[10,10,9],[10,10,10],[10,10,11],[10,11,2],[10,11,3],[10,11,4],[10,11,5],[10,11,6],[10,11,7],[10,11,8],[10,11,9],[10,11,10],[10,11,11],[10,11,12]]

def indices13_4 : List (Nat × Nat) := [(254,255),(253,256),(257,258),(259,260),(261,262),(263,264),(265,266),(267,268),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked13_4 : stepCheck (tableFrame 13) source13_4 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14
    source13_4 indices13_4 (by decide +kernel)

#print axioms checked13_4

def source13_5 : List (List Nat) := [[10,11,13],[10,12,3],[10,12,4],[10,12,5],[10,12,6],[10,12,7],[10,12,8],[10,12,9],[10,12,10],[10,12,11],[10,12,12],[10,12,13],[10,13,4],[10,13,5],[10,13,6],[10,13,7],[10,13,8],[10,13,9],[10,13,10],[10,13,11],[10,13,12],[10,13,13],[10,13,14],[10,13,15],[10,14,5],[10,14,6],[10,14,7],[10,14,8],[10,14,9],[10,14,10],[10,14,11],[10,14,12]]

def indices13_5 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked13_5 : stepCheck (tableFrame 13) source13_5 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14
    source13_5 indices13_5 (by decide +kernel)

#print axioms checked13_5

def source13_6 : List (List Nat) := [[10,14,13],[10,14,14],[10,14,15],[10,15,7],[10,15,9],[10,15,10],[10,15,11],[10,15,12],[10,15,13],[10,15,14],[10,15,15],[10,15,16],[10,15,17],[10,16,8],[10,16,9],[10,16,10],[10,16,11],[10,16,12],[10,16,13],[10,16,14],[10,16,15],[10,16,16],[10,16,17],[10,16,18],[10,17,18],[10,18,3],[10,18,4],[10,18,5],[10,18,6],[10,18,7],[10,18,8],[10,18,9]]

def indices13_6 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked13_6 : stepCheck (tableFrame 13) source13_6 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14
    source13_6 indices13_6 (by decide +kernel)

#print axioms checked13_6

def source13_7 : List (List Nat) := [[11,18,10],[11,18,11],[11,18,12],[11,18,13],[11,18,14],[11,18,15],[11,18,16],[11,18,17],[11,18,18],[12,7,7],[12,7,8],[12,7,9],[12,7,10],[12,7,11],[12,7,12],[12,7,13],[12,7,14],[12,7,15],[12,7,16],[12,7,17],[12,8,8],[12,8,9],[12,8,10],[12,9,0],[12,9,1],[12,9,2],[12,9,3],[12,9,4],[12,9,5],[12,9,6],[12,9,7],[12,9,8]]

def indices13_7 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked13_7 : stepCheck (tableFrame 13) source13_7 prefixes14 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 13) prefixes14
    source13_7 indices13_7 (by decide +kernel)

#print axioms checked13_7

end N228RootPrefix818
