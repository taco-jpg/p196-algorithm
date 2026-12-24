import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source15_174 : List (List Nat) := N228RootPrefix1817.extendOne [[13,15,14]]

def indices15_174 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_174 : stepCheck (tableFrame 15) source15_174 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_174 indices15_174 (by decide +kernel)

#print axioms checked15_174

def source15_175 : List (List Nat) := N228RootPrefix1817.extendOne [[13,15,15]]

def indices15_175 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_175 : stepCheck (tableFrame 15) source15_175 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_175 indices15_175 (by decide +kernel)

#print axioms checked15_175

def source15_176 : List (List Nat) := N228RootPrefix1817.extendOne [[13,15,16]]

def indices15_176 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_176 : stepCheck (tableFrame 15) source15_176 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_176 indices15_176 (by decide +kernel)

#print axioms checked15_176

def source15_177 : List (List Nat) := N228RootPrefix1817.extendOne [[13,15,18]]

def indices15_177 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_177 : stepCheck (tableFrame 15) source15_177 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_177 indices15_177 (by decide +kernel)

#print axioms checked15_177

def source15_178 : List (List Nat) := N228RootPrefix1817.extendOne [[13,16,9]]

def indices15_178 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_178 : stepCheck (tableFrame 15) source15_178 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_178 indices15_178 (by decide +kernel)

#print axioms checked15_178

def source15_179 : List (List Nat) := N228RootPrefix1817.extendOne [[14,16,9]]

def indices15_179 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_179 : stepCheck (tableFrame 15) source15_179 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_179 indices15_179 (by decide +kernel)

#print axioms checked15_179

end N228RootPrefix818
