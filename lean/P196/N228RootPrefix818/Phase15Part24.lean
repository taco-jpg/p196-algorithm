import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source15_144 : List (List Nat) := N228RootPrefix1817.extendOne [[13,11,12]]

def indices15_144 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_144 : stepCheck (tableFrame 15) source15_144 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_144 indices15_144 (by decide +kernel)

#print axioms checked15_144

def source15_145 : List (List Nat) := N228RootPrefix1817.extendOne [[13,11,13]]

def indices15_145 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_145 : stepCheck (tableFrame 15) source15_145 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_145 indices15_145 (by decide +kernel)

#print axioms checked15_145

def source15_146 : List (List Nat) := N228RootPrefix1817.extendOne [[13,11,14]]

def indices15_146 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_146 : stepCheck (tableFrame 15) source15_146 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_146 indices15_146 (by decide +kernel)

#print axioms checked15_146

def source15_147 : List (List Nat) := N228RootPrefix1817.extendOne [[13,11,15]]

def indices15_147 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_147 : stepCheck (tableFrame 15) source15_147 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_147 indices15_147 (by decide +kernel)

#print axioms checked15_147

def source15_148 : List (List Nat) := N228RootPrefix1817.extendOne [[13,12,5]]

def indices15_148 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_148 : stepCheck (tableFrame 15) source15_148 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_148 indices15_148 (by decide +kernel)

#print axioms checked15_148

def source15_149 : List (List Nat) := N228RootPrefix1817.extendOne [[13,12,6]]

def indices15_149 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_149 : stepCheck (tableFrame 15) source15_149 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_149 indices15_149 (by decide +kernel)

#print axioms checked15_149

end N228RootPrefix818
