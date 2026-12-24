import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source7_18 : List (List Nat) := N228RootPrefix1817.extendOne [[8,15,12]]

def indices7_18 : List (Nat × Nat) := [(666,667),(668,669),(670,671),(672,673),(674,675),(676,677),(678,679),(680,681),(682,683),(674,684),(685,686),(687,688),(689,690),(691,692),(693,694),(695,696),(697,698),(699,700),(701,702)]

theorem checked7_18 : stepCheck (tableFrame 7) source7_18 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_18 indices7_18 (by decide +kernel)

#print axioms checked7_18

def source7_19 : List (List Nat) := N228RootPrefix1817.extendOne [[9,8,8]]

def indices7_19 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked7_19 : stepCheck (tableFrame 7) source7_19 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_19 indices7_19 (by decide +kernel)

#print axioms checked7_19

def source7_20 : List (List Nat) := N228RootPrefix1817.extendOne [[9,8,9]]

def indices7_20 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked7_20 : stepCheck (tableFrame 7) source7_20 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_20 indices7_20 (by decide +kernel)

#print axioms checked7_20

def source7_21 : List (List Nat) := N228RootPrefix1817.extendOne [[9,8,10]]

def indices7_21 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked7_21 : stepCheck (tableFrame 7) source7_21 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_21 indices7_21 (by decide +kernel)

#print axioms checked7_21

def source7_22 : List (List Nat) := N228RootPrefix1817.extendOne [[9,9,1]]

def indices7_22 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked7_22 : stepCheck (tableFrame 7) source7_22 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_22 indices7_22 (by decide +kernel)

#print axioms checked7_22

def source7_23 : List (List Nat) := N228RootPrefix1817.extendOne [[9,9,2]]

def indices7_23 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked7_23 : stepCheck (tableFrame 7) source7_23 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_23 indices7_23 (by decide +kernel)

#print axioms checked7_23

end N228RootPrefix818
