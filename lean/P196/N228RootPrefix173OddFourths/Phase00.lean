import P196.N228RootPrefix173OddFourths.Data

namespace N228RootPrefix173OddFourths
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source0_0 : List (List Nat) := [[17,3,1,13,0],[17,3,1,13,1],[17,3,1,13,2],[17,3,1,13,3],[17,3,1,13,4],[17,3,1,13,9],[17,3,1,13,10],[17,3,1,13,11],[17,3,1,13,12],[17,3,1,13,13],[17,3,1,15,0],[17,3,1,15,1],[17,3,1,15,2],[17,3,1,15,3],[17,3,1,15,4],[17,3,1,15,9],[17,3,1,15,10],[17,3,1,15,11],[17,3,1,15,12],[17,3,1,15,13],[17,3,1,15,18]]

def indices0_0 : List (Nat × Nat) := [(1,1),(2,2),(3,3),(4,4),(5,5),(0,1),(2,2),(3,3),(4,4),(5,5),(7,7),(8,8),(9,9),(10,10),(11,11),(6,7),(8,8),(9,9),(10,10),(11,11),(12,12)]

theorem indexed0_0 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_0 indices0_0 = true := by
  decide +kernel

theorem checked0_0 : stepCheck (tableFrame 0) source0_0 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1 source0_0
    indices0_0 indexed0_0

theorem check0 : stepCheck (tableFrame 0) prefixes0 prefixes1 = true := by
  have hs : prefixes0 = source0_0 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    checked0_0

theorem step0 (Q Z : List Nat) (he : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  transfer (tableFrame 0) prefixes0 prefixes1 Q Z (by decide)
    (by decide) (by decide) check0 hp he

def source1_0 : List (List Nat) := [[12,11,4,5,3],[12,11,4,5,4],[12,11,4,5,5],[12,11,4,5,6],[12,11,4,5,7],[12,11,4,5,8],[12,11,4,7,5],[12,11,4,7,6],[12,11,4,7,7],[12,11,4,7,8],[12,11,4,7,9],[12,11,4,7,10],[12,11,4,7,15]]

def indices1_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,23),(21,22),(24,25)]

theorem indexed1_0 : N228IndexedPrefixCertificate.check
    (tableFrame 1) prefixes2 source1_0 indices1_0 = true := by
  decide +kernel

theorem checked1_0 : stepCheck (tableFrame 1) source1_0 prefixes2 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 1) prefixes2 source1_0
    indices1_0 indexed1_0

theorem check1 : stepCheck (tableFrame 1) prefixes1 prefixes2 = true := by
  have hs : prefixes1 = source1_0 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    checked1_0

theorem step1 (Q Z : List Nat) (he : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  transfer (tableFrame 1) prefixes1 prefixes2 Q Z (by decide)
    (by decide) (by decide) check1 hp he

def source2_0 : List (List Nat) := [[6,3,9,10,6],[6,3,9,10,7],[6,3,9,10,8],[6,3,9,10,9],[6,3,9,10,10],[6,3,9,10,11],[6,3,9,10,12],[6,3,9,10,13],[6,3,9,10,14],[6,3,9,10,15],[6,3,9,10,16],[6,3,9,10,17],[6,3,9,14,10],[6,3,9,14,11],[6,3,9,14,12],[6,3,9,14,13],[6,3,9,14,14],[6,3,9,14,15],[6,3,9,14,16],[6,3,9,14,17],[6,3,9,14,18],[6,3,9,15,0],[6,3,9,15,1],[6,3,9,15,9]]

def indices2_0 : List (Nat × Nat) := [(7,7),(8,8),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(20,20),(21,21),(19,20)]

theorem indexed2_0 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_0 indices2_0 = true := by
  decide +kernel

theorem checked2_0 : stepCheck (tableFrame 2) source2_0 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_0
    indices2_0 indexed2_0

def source2_1 : List (List Nat) := [[6,3,9,15,10],[6,3,9,15,11]]

def indices2_1 : List (Nat × Nat) := [(21,21),(22,22)]

theorem indexed2_1 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_1 indices2_1 = true := by
  decide +kernel

theorem checked2_1 : stepCheck (tableFrame 2) source2_1 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_1
    indices2_1 indexed2_1

theorem check2 : stepCheck (tableFrame 2) prefixes2 prefixes3 = true := by
  have hs : prefixes2 = source2_0 ++ (source2_1) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked2_0 (checked2_1)

theorem step2 (Q Z : List Nat) (he : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  transfer (tableFrame 2) prefixes2 prefixes3 Q Z (by decide)
    (by decide) (by decide) check2 hp he

def source3_0 : List (List Nat) := [[10,9,13,0,0],[10,9,13,0,1],[10,9,13,0,2],[10,9,13,0,3],[10,9,13,0,4],[10,9,13,0,5],[10,9,13,0,6],[10,9,13,0,7],[10,9,13,0,8],[10,9,13,0,9],[10,9,13,4,6],[10,9,13,4,7],[10,9,13,4,8],[10,9,13,4,9],[10,9,13,4,10],[10,9,13,4,11],[10,9,13,4,12],[10,9,13,4,13],[10,9,13,4,14],[10,9,13,5,5],[10,9,13,5,6],[10,9,13,5,7],[10,9,13,5,8]]

def indices3_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,36),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40),(41,42),(43,44)]

theorem indexed3_0 : N228IndexedPrefixCertificate.check
    (tableFrame 3) prefixes4 source3_0 indices3_0 = true := by
  decide +kernel

theorem checked3_0 : stepCheck (tableFrame 3) source3_0 prefixes4 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 3) prefixes4 source3_0
    indices3_0 indexed3_0

theorem check3 : stepCheck (tableFrame 3) prefixes3 prefixes4 = true := by
  have hs : prefixes3 = source3_0 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    checked3_0

theorem step3 (Q Z : List Nat) (he : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  transfer (tableFrame 3) prefixes3 prefixes4 Q Z (by decide)
    (by decide) (by decide) check3 hp he

#print axioms step3
end N228RootPrefix173OddFourths
