import P196.N228RootPrefix818.Data

namespace N228RootPrefix818
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source21_4 : List (List Nat) := [[1,10,12],[1,10,13],[1,10,14],[1,10,15],[1,10,16],[1,10,17],[1,10,18],[1,11,0],[1,11,1],[1,11,2],[1,11,3],[1,11,4],[1,11,5],[1,11,6],[1,11,7],[1,11,8],[1,11,9],[2,2,0],[2,2,1],[2,2,2],[2,2,3],[2,2,4],[2,2,5],[2,2,6],[2,3,0],[2,3,1],[2,3,2],[2,3,3],[2,3,4],[2,3,5],[2,3,6],[2,3,7]]

def indices21_4 : List (Nat × Nat) := [(27,27),(27,27),(27,27),(27,27),(27,27),(27,27),(27,27),(28,28),(28,28),(28,28),(28,28),(28,28),(28,28),(28,28),(28,28),(28,28),(28,29),(31,31),(31,31),(31,31),(31,31),(31,31),(31,31),(31,31),(32,32),(32,32),(32,32),(32,32),(32,32),(32,32),(32,32),(32,32)]

theorem checked21_4 : stepCheck (tableFrame 21) source21_4 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22
    source21_4 indices21_4 (by decide +kernel)

#print axioms checked21_4

def source21_5 : List (List Nat) := [[2,3,8],[2,3,9],[2,3,10],[2,3,11],[2,4,1],[2,4,2],[2,4,3],[2,4,4],[2,4,5],[2,4,6],[2,4,7],[2,4,8],[2,4,9],[2,4,10],[2,5,2],[2,5,3],[2,5,4],[2,5,5],[2,5,6],[2,5,7],[2,5,8],[2,5,9],[2,5,10],[2,5,11],[2,5,12],[2,5,13],[2,6,3],[2,6,4],[2,6,5],[2,6,6],[2,6,7],[2,6,8]]

def indices21_5 : List (Nat × Nat) := [(32,32),(32,33),(33,33),(33,33),(34,34),(34,34),(34,34),(34,34),(34,34),(34,34),(34,34),(34,34),(34,35),(35,35),(36,36),(36,36),(36,36),(36,36),(36,36),(36,36),(36,36),(36,37),(37,37),(37,37),(37,37),(37,37),(38,38),(38,38),(38,38),(38,38),(38,38),(38,38)]

theorem checked21_5 : stepCheck (tableFrame 21) source21_5 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22
    source21_5 indices21_5 (by decide +kernel)

#print axioms checked21_5

def source21_6 : List (List Nat) := [[2,6,9],[2,6,10],[2,6,11],[2,6,12],[2,6,13],[2,6,14],[2,7,4],[2,7,5],[2,7,6],[2,7,7],[2,7,8],[2,7,9],[2,7,10],[2,7,11],[2,7,12],[2,7,13],[2,7,14],[2,7,15],[2,8,5],[2,8,6],[2,8,7],[2,8,8],[2,8,9],[2,8,10],[2,8,11],[2,8,12],[2,8,13],[2,8,14],[2,8,15],[2,8,16],[2,9,7],[2,9,13]]

def indices21_6 : List (Nat × Nat) := [(38,39),(39,39),(39,39),(39,39),(39,39),(39,39),(40,40),(40,40),(40,40),(40,40),(40,40),(40,41),(41,41),(41,41),(41,41),(41,41),(41,41),(41,41),(42,42),(42,42),(42,42),(42,42),(42,43),(43,43),(43,43),(43,43),(43,43),(43,43),(43,43),(43,43),(44,44),(50,50)]

theorem checked21_6 : stepCheck (tableFrame 21) source21_6 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22
    source21_6 indices21_6 (by decide +kernel)

#print axioms checked21_6

def source21_7 : List (List Nat) := [[2,9,14],[2,9,15],[2,9,16],[2,9,17],[2,10,8],[2,10,9],[2,10,10],[2,10,11],[2,10,12],[2,10,13],[2,10,14],[2,10,15],[2,10,16],[2,10,17],[2,10,18],[2,11,18],[2,12,5],[2,12,6],[2,12,7],[2,12,8],[2,12,9]]

def indices21_7 : List (Nat × Nat) := [(50,50),(50,50),(50,50),(50,50),(45,45),(45,46),(46,46),(46,46),(46,46),(46,46),(46,46),(46,46),(46,46),(46,46),(46,46),(47,47),(48,48),(48,48),(48,48),(48,48),(48,49)]

theorem checked21_7 : stepCheck (tableFrame 21) source21_7 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22
    source21_7 indices21_7 (by decide +kernel)

#print axioms checked21_7

end N228RootPrefix818
