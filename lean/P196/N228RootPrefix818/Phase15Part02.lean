import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source15_12 : List (List Nat) := N228RootPrefix1817.extendOne [[9,7,14]]

def indices15_12 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_12 : stepCheck (tableFrame 15) source15_12 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_12 indices15_12 (by decide +kernel)

#print axioms checked15_12

def source15_13 : List (List Nat) := N228RootPrefix1817.extendOne [[9,7,15]]

def indices15_13 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_13 : stepCheck (tableFrame 15) source15_13 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_13 indices15_13 (by decide +kernel)

#print axioms checked15_13

def source15_14 : List (List Nat) := N228RootPrefix1817.extendOne [[10,2,9]]

def indices15_14 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_14 : stepCheck (tableFrame 15) source15_14 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_14 indices15_14 (by decide +kernel)

#print axioms checked15_14

def source15_15 : List (List Nat) := N228RootPrefix1817.extendOne [[10,3,0]]

def indices15_15 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_15 : stepCheck (tableFrame 15) source15_15 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_15 indices15_15 (by decide +kernel)

#print axioms checked15_15

def source15_16 : List (List Nat) := N228RootPrefix1817.extendOne [[10,9,15]]

def indices15_16 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_16 : stepCheck (tableFrame 15) source15_16 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_16 indices15_16 (by decide +kernel)

#print axioms checked15_16

def source15_17 : List (List Nat) := N228RootPrefix1817.extendOne [[10,10,8]]

def indices15_17 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_17 : stepCheck (tableFrame 15) source15_17 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_17 indices15_17 (by decide +kernel)

#print axioms checked15_17

end N228RootPrefix818
