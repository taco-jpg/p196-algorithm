import P196.N228RootPrefix173EvenFourths.Data

namespace N228RootPrefix173EvenFourths
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source0_0 : List (List Nat) := [[17,3,1,14,0],[17,3,1,14,1],[17,3,1,14,9],[17,3,1,16,0],[17,3,1,16,1],[17,3,1,16,2],[17,3,1,16,3],[17,3,1,16,9]]

def indices0_0 : List (Nat × Nat) := [(1,1),(2,2),(0,1),(4,4),(5,5),(6,6),(7,7),(3,4)]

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

def source1_0 : List (List Nat) := [[12,11,4,6,4],[12,11,4,6,5],[12,11,4,6,6],[12,11,4,8,6],[12,11,4,8,7],[12,11,4,8,8],[12,11,4,8,9],[12,11,4,8,10]]

def indices1_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,15),(13,14)]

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

def source2_0 : List (List Nat) := [[6,3,9,12,8],[6,3,9,12,9],[6,3,9,12,10],[6,3,9,12,11],[6,3,9,12,12],[6,3,9,12,13],[6,3,9,16,12],[6,3,9,16,13],[6,3,9,16,14],[6,3,9,16,15],[6,3,9,16,16],[6,3,9,16,17],[6,3,9,16,18],[6,3,9,17,0],[6,3,9,17,1],[6,3,9,17,9]]

def indices2_0 : List (Nat × Nat) := [(6,6),(0,1),(2,2),(3,3),(4,4),(5,5),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(15,15),(16,16),(14,15)]

theorem indexed2_0 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_0 indices2_0 = true := by
  decide +kernel

theorem checked2_0 : stepCheck (tableFrame 2) source2_0 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3 source2_0
    indices2_0 indexed2_0

theorem check2 : stepCheck (tableFrame 2) prefixes2 prefixes3 = true := by
  have hs : prefixes2 = source2_0 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    checked2_0

theorem step2 (Q Z : List Nat) (he : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  transfer (tableFrame 2) prefixes2 prefixes3 Q Z (by decide)
    (by decide) (by decide) check2 hp he

def source3_0 : List (List Nat) := [[10,9,13,2,2],[10,9,13,2,3],[10,9,13,2,4],[10,9,13,2,5],[10,9,13,2,6],[10,9,13,2,7],[10,9,13,2,11],[10,9,13,6,10],[10,9,13,6,11],[10,9,13,6,12],[10,9,13,6,13],[10,9,13,6,14],[10,9,13,6,15],[10,9,13,6,16],[10,9,13,7,7],[10,9,13,7,8],[10,9,13,7,9]]

def indices3_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33)]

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
end N228RootPrefix173EvenFourths
