import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source15_0 : List (List Nat) := [[8,6,4],[8,6,5],[8,6,6],[8,6,7],[8,6,8],[8,6,9],[8,6,10],[8,6,11],[8,6,12],[8,6,13],[8,6,14],[8,7,5],[8,7,6],[8,7,7],[8,7,8],[8,7,9],[8,7,10],[8,7,11],[8,7,12],[8,7,13],[8,8,6],[8,8,7],[8,8,8],[8,8,9],[8,8,15],[8,10,18],[9,1,9],[9,1,10],[9,1,11],[9,1,12],[9,1,13],[9,1,14]]

def indices15_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_0 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_0 indices15_0 = true := by
  decide +kernel

theorem checked15_0 : stepCheck (tableFrame 15) source15_0 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_0
    indices15_0 indexed15_0

def source15_1 : List (List Nat) := [[9,1,15],[9,1,16],[9,1,17],[9,1,18],[9,2,0],[9,2,1],[9,2,2],[9,2,4],[9,2,5],[9,2,6],[9,2,7],[9,2,8],[9,2,9],[9,2,10],[9,3,1],[9,3,2],[9,3,3],[9,7,9],[9,7,10],[9,7,11],[9,7,12],[9,7,13],[9,7,14],[9,8,7],[9,8,8],[9,8,15],[9,8,16],[9,9,7],[10,4,0],[10,4,1],[10,4,2],[10,4,3]]

def indices15_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_1 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_1 indices15_1 = true := by
  decide +kernel

theorem checked15_1 : stepCheck (tableFrame 15) source15_1 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_1
    indices15_1 indexed15_1

def source15_2 : List (List Nat) := [[10,4,4],[10,4,5],[10,4,6],[10,4,7],[10,4,8],[10,4,9],[10,4,10],[10,5,1],[10,5,2],[10,5,3],[10,5,4],[10,5,5],[10,6,2],[10,6,3],[10,6,4],[10,6,5],[10,6,6],[10,6,7],[10,6,8],[10,6,9],[10,6,10],[10,6,11],[10,6,12],[10,7,3],[10,7,4],[10,7,5],[10,8,6],[10,8,7],[10,8,8],[10,8,9],[10,8,10],[10,8,11]]

def indices15_2 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_2 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_2 indices15_2 = true := by
  decide +kernel

theorem checked15_2 : stepCheck (tableFrame 15) source15_2 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_2
    indices15_2 indexed15_2

def source15_3 : List (List Nat) := [[10,8,12],[10,8,13],[10,10,8],[10,10,9],[10,10,10],[10,10,11],[10,10,12],[10,10,13],[10,11,7],[10,11,8],[10,11,9],[10,11,10],[10,11,11],[10,11,12],[10,11,13],[10,11,14],[10,11,15],[10,11,16],[10,11,17],[10,11,18],[11,3,9],[11,3,10],[11,3,12],[11,3,13],[11,3,14],[11,3,15],[11,3,16],[11,3,17],[11,3,18],[11,4,0],[11,4,1],[11,4,2]]

def indices15_3 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_3 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_3 indices15_3 = true := by
  decide +kernel

theorem checked15_3 : stepCheck (tableFrame 15) source15_3 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_3
    indices15_3 indexed15_3

def source15_4 : List (List Nat) := [[11,4,3],[11,4,4],[11,4,5],[11,4,6],[11,4,7],[11,4,8],[11,4,9],[11,4,10],[11,5,1],[11,5,2],[11,5,3],[11,5,4],[11,5,5],[11,5,6],[11,5,7],[11,5,8],[11,5,9],[11,5,10],[11,5,11],[11,6,3],[11,6,4],[11,6,5],[11,6,6],[11,6,7],[11,6,8],[11,6,9],[11,6,10],[11,6,11],[11,7,3],[11,7,4],[11,7,5],[11,7,6]]

def indices15_4 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_4 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_4 indices15_4 = true := by
  decide +kernel

theorem checked15_4 : stepCheck (tableFrame 15) source15_4 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_4
    indices15_4 indexed15_4

def source15_5 : List (List Nat) := [[11,7,7],[11,7,8],[11,7,9],[11,7,10],[11,7,11],[11,7,12],[11,7,13],[11,8,5],[11,8,6],[11,8,7],[11,8,8],[11,8,9],[11,8,10],[11,8,11],[11,8,12],[11,8,13],[11,8,14],[11,9,5],[11,9,6],[11,9,7],[11,9,8],[11,9,9],[11,9,10],[11,9,11],[11,9,12],[11,9,13],[11,9,14],[11,9,15],[11,11,9],[11,11,10],[11,11,11],[11,11,12]]

def indices15_5 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(15,16),(17,18),(19,20)]

theorem indexed15_5 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_5 indices15_5 = true := by
  decide +kernel

theorem checked15_5 : stepCheck (tableFrame 15) source15_5 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_5
    indices15_5 indexed15_5

def source15_6 : List (List Nat) := [[11,11,13],[11,11,14],[11,11,15],[11,11,16],[11,12,16],[11,12,17],[11,12,18],[11,13,9],[11,13,10],[11,13,11],[11,13,12],[11,13,13],[11,13,14],[11,13,15],[11,13,16],[13,7,6],[13,7,7],[13,7,8],[13,7,9],[13,7,10],[13,8,1],[13,8,2],[13,8,3],[13,8,4],[13,8,5],[13,8,6],[13,8,7],[13,8,8],[13,8,9],[13,9,2],[13,9,3],[13,9,4]]

def indices15_6 : List (Nat × Nat) := [(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44),(45,46),(47,48),(49,50),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_6 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_6 indices15_6 = true := by
  decide +kernel

theorem checked15_6 : stepCheck (tableFrame 15) source15_6 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_6
    indices15_6 indexed15_6

def source15_7 : List (List Nat) := [[13,9,5],[13,9,11],[13,13,16],[13,14,7],[13,14,8],[13,14,9],[13,14,10],[13,14,11],[13,14,12],[13,14,13],[13,14,14],[13,14,15],[13,14,16],[13,15,14],[13,15,15],[13,15,16],[13,15,17],[13,15,18],[14,7,8],[14,7,9],[14,7,10],[14,8,1],[14,8,2],[14,8,3],[14,8,4],[14,8,5],[14,8,6],[14,8,7],[14,8,8],[14,8,9],[14,8,10],[14,8,11]]

def indices15_7 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_7 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_7 indices15_7 = true := by
  decide +kernel

theorem checked15_7 : stepCheck (tableFrame 15) source15_7 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_7
    indices15_7 indexed15_7

def source15_8 : List (List Nat) := [[14,16,9],[14,16,10],[14,16,11],[14,16,12],[14,16,13],[14,16,14],[14,16,15],[14,16,16],[14,16,17],[14,16,18],[14,17,0],[14,17,1],[14,17,2],[14,17,3],[14,17,4],[14,17,5],[14,17,9]]

def indices15_8 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed15_8 : N228IndexedPrefixCertificate.check
    (tableFrame 15) prefixes16 source15_8 indices15_8 = true := by
  decide +kernel

theorem checked15_8 : stepCheck (tableFrame 15) source15_8 prefixes16 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 15) prefixes16 source15_8
    indices15_8 indexed15_8

theorem check15 : stepCheck (tableFrame 15) prefixes15 prefixes16 = true := by
  have hs : prefixes15 = source15_0 ++ source15_1 ++ source15_2 ++ source15_3 ++ source15_4 ++ source15_5 ++ source15_6 ++ source15_7 ++ source15_8 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked15_0) checked15_1) checked15_2) checked15_3) checked15_4) checked15_5) checked15_6) checked15_7) checked15_8

theorem step15 (Q Z : List Nat) (hE : Accept (tableFrame 15) Q Z)
    (hp : HasPrefix prefixes15 Q) : HasPrefix prefixes16 Z :=
  transfer (tableFrame 15) prefixes15 prefixes16 Q Z (by decide)
    (by decide) (by decide) check15 hp hE

#print axioms step15
end N228RootPrefix173Third
