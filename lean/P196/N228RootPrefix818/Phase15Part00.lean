import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source15_0 : List (List Nat) := N228RootPrefix1817.extendOne [[9,6,12]]

def indices15_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_0 : stepCheck (tableFrame 15) source15_0 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_0 indices15_0 (by decide +kernel)

#print axioms checked15_0

def source15_1 : List (List Nat) := N228RootPrefix1817.extendOne [[9,6,13]]

def indices15_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_1 : stepCheck (tableFrame 15) source15_1 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_1 indices15_1 (by decide +kernel)

#print axioms checked15_1

def source15_2 : List (List Nat) := N228RootPrefix1817.extendOne [[9,6,14]]

def indices15_2 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_2 : stepCheck (tableFrame 15) source15_2 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_2 indices15_2 (by decide +kernel)

#print axioms checked15_2

def source15_3 : List (List Nat) := N228RootPrefix1817.extendOne [[9,7,5]]

def indices15_3 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_3 : stepCheck (tableFrame 15) source15_3 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_3 indices15_3 (by decide +kernel)

#print axioms checked15_3

def source15_4 : List (List Nat) := N228RootPrefix1817.extendOne [[9,7,6]]

def indices15_4 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_4 : stepCheck (tableFrame 15) source15_4 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_4 indices15_4 (by decide +kernel)

#print axioms checked15_4

def source15_5 : List (List Nat) := N228RootPrefix1817.extendOne [[9,7,7]]

def indices15_5 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_5 : stepCheck (tableFrame 15) source15_5 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_5 indices15_5 (by decide +kernel)

#print axioms checked15_5

end N228RootPrefix818
