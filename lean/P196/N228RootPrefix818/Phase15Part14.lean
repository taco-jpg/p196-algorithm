import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source15_84 : List (List Nat) := N228RootPrefix1817.extendOne [[11,11,16]]

def indices15_84 : List (Nat × Nat) := [(574,575),(576,577),(578,579),(580,581),(582,583),(584,585),(586,587),(588,589),(590,591),(582,592),(593,594),(595,596),(597,598),(599,600),(601,602),(603,604),(605,606),(607,608),(609,610)]

theorem checked15_84 : stepCheck (tableFrame 15) source15_84 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_84 indices15_84 (by decide +kernel)

#print axioms checked15_84

def source15_85 : List (List Nat) := N228RootPrefix1817.extendOne [[11,11,17]]

def indices15_85 : List (Nat × Nat) := [(611,612),(613,614),(615,616),(617,618),(619,620),(621,622),(623,624),(625,626),(627,628),(619,629),(630,631),(632,633),(634,635),(636,637),(638,639),(640,641),(642,643),(644,645),(646,647)]

theorem checked15_85 : stepCheck (tableFrame 15) source15_85 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_85 indices15_85 (by decide +kernel)

#print axioms checked15_85

def source15_86 : List (List Nat) := N228RootPrefix1817.extendOne [[12,6,1]]

def indices15_86 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_86 : stepCheck (tableFrame 15) source15_86 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_86 indices15_86 (by decide +kernel)

#print axioms checked15_86

def source15_87 : List (List Nat) := N228RootPrefix1817.extendOne [[12,6,2]]

def indices15_87 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_87 : stepCheck (tableFrame 15) source15_87 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_87 indices15_87 (by decide +kernel)

#print axioms checked15_87

def source15_88 : List (List Nat) := N228RootPrefix1817.extendOne [[13,6,9]]

def indices15_88 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_88 : stepCheck (tableFrame 15) source15_88 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_88 indices15_88 (by decide +kernel)

#print axioms checked15_88

def source15_89 : List (List Nat) := N228RootPrefix1817.extendOne [[13,7,0]]

def indices15_89 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked15_89 : stepCheck (tableFrame 15) source15_89 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16
    source15_89 indices15_89 (by decide +kernel)

#print axioms checked15_89

end N228RootPrefix818
