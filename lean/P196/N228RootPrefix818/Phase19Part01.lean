import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source19_4 : List (List Nat) := [[8,5,8],[8,5,9],[8,5,10],[8,6,1],[8,6,2],[8,6,3],[8,6,4],[8,6,5],[8,6,6],[8,6,7],[8,6,8],[8,6,9],[8,6,10],[8,6,11],[8,7,8],[8,7,9],[8,7,10],[8,7,11],[8,7,12],[8,8,3],[8,8,4],[8,8,5],[8,8,6],[8,8,7],[8,8,8],[8,8,9],[8,8,10],[8,8,11],[8,8,12],[8,8,13],[8,9,12],[8,9,13]]

def indices19_4 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked19_4 : stepCheck (tableFrame 19) source19_4 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20
    source19_4 indices19_4 (by decide +kernel)

#print axioms checked19_4

def source19_5 : List (List Nat) := [[8,9,14],[8,10,5],[8,10,6],[8,10,7],[8,10,8],[8,10,9],[8,10,10],[8,10,11],[8,10,12],[8,10,13],[8,10,14],[8,10,15],[8,11,7],[8,11,8],[8,11,9],[8,11,10],[8,11,11],[8,11,12],[8,11,13],[8,11,14],[8,11,15],[8,11,16],[8,12,7],[9,5,9],[9,5,10],[9,5,11],[9,6,0],[9,7,0],[9,7,1],[9,7,2],[9,7,3],[9,7,4]]

def indices19_5 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem checked19_5 : stepCheck (tableFrame 19) source19_5 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20
    source19_5 indices19_5 (by decide +kernel)

#print axioms checked19_5

def source19_6 : List (List Nat) := [[9,7,5],[9,7,6],[9,7,7],[9,7,8],[9,7,9],[9,7,10],[9,8,1],[9,8,2],[9,8,3],[9,8,4],[9,8,5],[9,9,2],[9,9,3],[9,9,4],[9,9,5],[9,9,6],[9,9,7],[9,9,8],[9,9,9],[9,9,10],[9,9,11],[9,9,12],[9,10,3],[9,10,4],[9,10,5],[9,10,6],[9,10,7],[9,10,8],[9,10,9],[9,11,4],[9,11,5],[9,11,6]]

def indices19_6 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18),(9,19),(20,21),(22,23),(24,25)]

theorem checked19_6 : stepCheck (tableFrame 19) source19_6 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20
    source19_6 indices19_6 (by decide +kernel)

#print axioms checked19_6

def source19_7 : List (List Nat) := [[9,11,7],[9,11,8],[9,11,9],[9,11,10],[9,11,11],[9,11,12],[9,11,13],[9,11,14],[9,12,5],[9,12,6],[9,12,7],[9,12,8],[9,12,9],[9,12,10],[9,12,11],[9,12,12],[9,12,13],[9,13,6],[9,13,7],[9,13,8],[9,13,9],[9,13,10],[9,13,11],[9,13,12],[9,13,13],[9,13,14],[9,13,15],[9,13,16],[9,14,7],[9,14,8],[9,14,9],[9,14,10]]

def indices19_7 : List (Nat × Nat) := [(26,27),(28,29),(20,30),(31,32),(33,34),(35,36),(37,38),(39,40),(42,43),(44,45),(46,47),(48,49),(41,50),(51,52),(53,54),(55,56),(57,58),(60,61),(62,63),(64,65),(59,66),(67,68),(69,70),(71,72),(73,74),(75,76),(77,78),(79,80),(82,83),(84,85),(81,86),(87,88)]

theorem checked19_7 : stepCheck (tableFrame 19) source19_7 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20
    source19_7 indices19_7 (by decide +kernel)

#print axioms checked19_7

end N228RootPrefix818
