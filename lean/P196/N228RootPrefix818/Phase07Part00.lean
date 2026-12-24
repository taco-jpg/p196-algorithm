import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source7_0 : List (List Nat) := N228RootPrefix1817.extendOne [[8,12,10]]

def indices7_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(8,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36)]

theorem checked7_0 : stepCheck (tableFrame 7) source7_0 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_0 indices7_0 (by decide +kernel)

#print axioms checked7_0

def source7_1 : List (List Nat) := N228RootPrefix1817.extendOne [[8,12,11]]

def indices7_1 : List (Nat × Nat) := [(37,38),(39,40),(41,42),(43,44),(45,46),(47,48),(49,50),(51,52),(53,54),(45,55),(56,57),(58,59),(60,61),(62,63),(64,65),(66,67),(68,69),(70,71),(72,73)]

theorem checked7_1 : stepCheck (tableFrame 7) source7_1 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_1 indices7_1 (by decide +kernel)

#print axioms checked7_1

def source7_2 : List (List Nat) := N228RootPrefix1817.extendOne [[8,12,12]]

def indices7_2 : List (Nat × Nat) := [(74,75),(76,77),(78,79),(80,81),(82,83),(84,85),(86,87),(88,89),(90,91),(82,92),(93,94),(95,96),(97,98),(99,100),(101,102),(103,104),(105,106),(107,108),(109,110)]

theorem checked7_2 : stepCheck (tableFrame 7) source7_2 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_2 indices7_2 (by decide +kernel)

#print axioms checked7_2

def source7_3 : List (List Nat) := N228RootPrefix1817.extendOne [[8,12,13]]

def indices7_3 : List (Nat × Nat) := [(111,112),(113,114),(115,116),(117,118),(119,120),(121,122),(123,124),(125,126),(127,128),(119,129),(130,131),(132,133),(134,135),(136,137),(138,139),(140,141),(142,143),(144,145),(146,147)]

theorem checked7_3 : stepCheck (tableFrame 7) source7_3 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_3 indices7_3 (by decide +kernel)

#print axioms checked7_3

def source7_4 : List (List Nat) := N228RootPrefix1817.extendOne [[8,12,14]]

def indices7_4 : List (Nat × Nat) := [(148,149),(150,151),(152,153),(154,155),(156,157),(158,159),(160,161),(162,163),(164,165),(156,166),(167,168),(169,170),(171,172),(173,174),(175,176),(177,178),(179,180),(181,182),(183,184)]

theorem checked7_4 : stepCheck (tableFrame 7) source7_4 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_4 indices7_4 (by decide +kernel)

#print axioms checked7_4

def source7_5 : List (List Nat) := N228RootPrefix1817.extendOne [[8,13,5]]

def indices7_5 : List (Nat × Nat) := [(185,186),(187,188),(189,190),(191,192),(193,194),(195,196),(197,198),(199,200),(201,202),(203,213),(204,205),(206,207),(208,209),(210,211),(212,213),(214,215),(216,217),(218,219),(220,221)]

theorem checked7_5 : stepCheck (tableFrame 7) source7_5 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_5 indices7_5 (by decide +kernel)

#print axioms checked7_5

end N228RootPrefix818
