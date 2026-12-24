import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source21_0 : List (List Nat) := [[0,0,0],[0,0,1],[0,0,2],[0,0,3],[0,0,4],[0,0,5],[0,0,6],[0,1,0],[0,1,1],[0,1,2],[0,1,3],[0,1,4],[0,1,5],[0,1,6],[0,1,7],[0,1,8],[0,1,9],[0,1,10],[0,1,11],[0,2,1],[0,2,2],[0,2,10],[0,2,11],[0,3,2],[0,3,3],[0,3,4],[0,3,5],[0,3,6],[0,3,7],[0,3,8],[0,3,9],[0,3,10]]

def indices21_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(2,2),(2,2),(3,3),(3,3),(4,4),(4,4),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,5),(5,6),(6,6)]

theorem checked21_0 : stepCheck (tableFrame 21) source21_0 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22
    source21_0 indices21_0 (by decide +kernel)

#print axioms checked21_0

def source21_1 : List (List Nat) := [[0,3,11],[0,3,12],[0,3,13],[0,4,4],[0,4,5],[0,4,6],[0,4,7],[0,4,8],[0,4,9],[0,4,10],[0,4,11],[0,4,12],[0,4,13],[0,4,14],[0,5,7],[0,5,8],[0,5,9],[0,5,10],[0,5,11],[0,5,12],[0,5,13],[0,5,14],[0,5,15],[0,6,6],[0,6,7],[0,6,8],[0,6,9],[0,6,10],[0,6,11],[0,6,12],[0,6,13],[0,6,14]]

def indices21_1 : List (Nat × Nat) := [(6,6),(6,6),(6,6),(7,7),(7,7),(7,7),(7,7),(7,7),(7,8),(8,8),(8,8),(8,8),(8,8),(8,8),(9,9),(9,9),(9,10),(10,10),(10,10),(10,10),(10,10),(10,10),(10,10),(11,11),(11,11),(11,11),(11,12),(12,12),(12,12),(12,12),(12,12),(12,12)]

theorem checked21_1 : stepCheck (tableFrame 21) source21_1 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22
    source21_1 indices21_1 (by decide +kernel)

#print axioms checked21_1

def source21_2 : List (List Nat) := [[0,7,11],[0,7,12],[0,7,13],[0,7,14],[0,7,15],[0,7,16],[0,7,17],[0,8,8],[0,8,9],[0,8,10],[0,8,11],[0,8,12],[0,8,13],[0,8,14],[0,8,15],[0,8,16],[0,8,17],[0,8,18],[0,9,18],[0,10,5],[0,10,6],[0,10,7],[0,10,8],[0,10,9],[1,5,13],[1,6,4],[1,6,5],[1,6,6],[1,6,7],[1,6,8],[1,6,9],[1,6,10]]

def indices21_2 : List (Nat × Nat) := [(13,13),(13,13),(13,13),(13,13),(13,13),(13,13),(13,13),(14,14),(14,15),(15,15),(15,15),(15,15),(15,15),(15,15),(15,15),(15,15),(15,15),(15,15),(18,18),(16,16),(16,16),(16,16),(16,16),(16,17),(19,19),(20,20),(20,20),(20,20),(20,20),(20,20),(20,21),(21,21)]

theorem checked21_2 : stepCheck (tableFrame 21) source21_2 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22
    source21_2 indices21_2 (by decide +kernel)

#print axioms checked21_2

def source21_3 : List (List Nat) := [[1,6,11],[1,6,12],[1,6,13],[1,7,5],[1,7,6],[1,7,7],[1,7,8],[1,7,9],[1,7,10],[1,7,11],[1,7,12],[1,7,13],[1,7,14],[1,7,15],[1,8,6],[1,8,7],[1,8,8],[1,9,7],[1,9,8],[1,9,9],[1,9,10],[1,9,11],[1,9,12],[1,9,13],[1,9,14],[1,9,15],[1,9,16],[1,9,17],[1,10,8],[1,10,9],[1,10,10],[1,10,11]]

def indices21_3 : List (Nat × Nat) := [(21,21),(21,21),(21,21),(22,22),(22,22),(22,22),(22,22),(22,23),(23,23),(23,23),(23,23),(23,23),(23,23),(23,23),(24,24),(24,24),(24,24),(25,25),(25,25),(25,30),(30,30),(30,30),(30,30),(30,30),(30,30),(30,30),(30,30),(30,30),(26,26),(26,27),(27,27),(27,27)]

theorem checked21_3 : stepCheck (tableFrame 21) source21_3 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22
    source21_3 indices21_3 (by decide +kernel)

#print axioms checked21_3

end N228RootPrefix818
