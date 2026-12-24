import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source15_18 : List (List Nat) := N228RootPrefix1817.extendOne [[10,10,9]]

def indices15_18 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_18 : stepCheck (tableFrame 15) source15_18 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_18 indices15_18 (by decide +kernel)

#print axioms checked15_18

def source15_19 : List (List Nat) := N228RootPrefix1817.extendOne [[10,10,10]]

def indices15_19 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_19 : stepCheck (tableFrame 15) source15_19 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_19 indices15_19 (by decide +kernel)

#print axioms checked15_19

def source15_20 : List (List Nat) := N228RootPrefix1817.extendOne [[10,10,11]]

def indices15_20 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_20 : stepCheck (tableFrame 15) source15_20 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_20 indices15_20 (by decide +kernel)

#print axioms checked15_20

def source15_21 : List (List Nat) := N228RootPrefix1817.extendOne [[10,10,12]]

def indices15_21 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_21 : stepCheck (tableFrame 15) source15_21 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_21 indices15_21 (by decide +kernel)

#print axioms checked15_21

def source15_22 : List (List Nat) := N228RootPrefix1817.extendOne [[10,10,13]]

def indices15_22 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_22 : stepCheck (tableFrame 15) source15_22 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_22 indices15_22 (by decide +kernel)

#print axioms checked15_22

def source15_23 : List (List Nat) := N228RootPrefix1817.extendOne [[10,10,14]]

def indices15_23 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_23 : stepCheck (tableFrame 15) source15_23 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_23 indices15_23 (by decide +kernel)

#print axioms checked15_23

end N228RootPrefix818
