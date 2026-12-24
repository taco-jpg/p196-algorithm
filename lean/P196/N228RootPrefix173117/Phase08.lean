import P196.N228RootPrefix173117.Data

namespace N228RootPrefix173117
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source8_0 : List (List Nat) := [[3,1,9,5],[3,1,9,6],[3,1,9,7],[3,1,9,8],[3,2,0,3],[3,2,0,4],[3,2,0,5],[3,2,0,6],[3,2,1,7],[3,2,1,8],[3,2,1,9],[3,2,1,10],[3,2,1,11],[3,2,1,12],[3,2,1,13],[3,2,1,14],[3,2,1,15],[3,2,1,16],[3,2,1,17],[3,2,1,18],[3,2,2,0],[3,2,2,1],[3,2,2,2],[3,2,2,3]]

def indices8_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(14,14),(15,15),(16,17),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(18,18),(19,19),(20,20),(21,21)]

theorem indexed8_0 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_0 indices8_0 = true := by
  decide +kernel

theorem checked8_0 : stepCheck (tableFrame 8) source8_0 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_0
    indices8_0 indexed8_0

def source8_1 : List (List Nat) := [[3,2,2,4],[3,2,2,5],[3,2,2,6]]

def indices8_1 : List (Nat × Nat) := [(22,22),(23,23),(24,24)]

theorem indexed8_1 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_1 indices8_1 = true := by
  decide +kernel

theorem checked8_1 : stepCheck (tableFrame 8) source8_1 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_1
    indices8_1 indexed8_1

theorem check8 : stepCheck (tableFrame 8) prefixes8 prefixes9 = true := by
  have hs : prefixes8 = source8_0 ++ source8_1 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked8_0 (checked8_1)

theorem step8 (Q Z : List Nat) (he : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z :=
  transfer (tableFrame 8) prefixes8 prefixes9 Q Z (by decide)
    (by decide) (by decide) check8 hp he

def source9_0 : List (List Nat) := [[11,4,10,14],[11,4,10,15],[11,4,10,16],[11,4,10,17],[11,5,2,3],[11,5,2,4],[11,5,2,5],[11,5,2,6],[11,5,3,2],[11,5,3,3],[11,5,3,4],[11,5,3,5],[11,5,3,6],[11,5,3,7],[11,5,3,8],[11,5,3,9],[11,5,3,10],[11,5,3,11],[11,5,4,2],[11,5,4,3],[11,5,4,4],[11,5,4,5],[11,5,4,6],[11,5,4,7]]

def indices9_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,35),(31,32),(33,34),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47)]

theorem indexed9_0 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_0 indices9_0 = true := by
  decide +kernel

theorem checked9_0 : stepCheck (tableFrame 9) source9_0 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_0
    indices9_0 indexed9_0

def source9_1 : List (List Nat) := [[11,5,4,8]]

def indices9_1 : List (Nat × Nat) := [(48,49)]

theorem indexed9_1 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_1 indices9_1 = true := by
  decide +kernel

theorem checked9_1 : stepCheck (tableFrame 9) source9_1 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_1
    indices9_1 indexed9_1

theorem check9 : stepCheck (tableFrame 9) prefixes9 prefixes10 = true := by
  have hs : prefixes9 = source9_0 ++ source9_1 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked9_0 (checked9_1)

theorem step9 (Q Z : List Nat) (he : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z :=
  transfer (tableFrame 9) prefixes9 prefixes10 Q Z (by decide)
    (by decide) (by decide) check9 hp he

def source10_0 : List (List Nat) := [[3,10,1,9],[3,10,1,10],[3,10,1,11],[3,10,1,12],[3,10,1,13],[3,10,1,14],[3,10,1,15],[3,10,1,16],[3,11,4,6],[3,11,4,7],[3,11,4,8],[3,11,4,9],[3,11,4,10],[3,11,4,11],[3,11,4,12],[3,11,4,13],[3,11,6,4],[3,11,6,5],[3,11,6,6],[3,11,6,7],[3,11,6,8],[3,11,6,9],[3,11,6,10],[3,11,6,11]]

def indices10_0 : List (Nat × Nat) := [(7,8),(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(13,13),(14,14),(15,15),(16,17),(9,9),(10,10),(11,11),(12,12),(21,21),(22,22),(23,23),(24,24),(25,25),(26,27),(18,18),(19,19)]

theorem indexed10_0 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_0 indices10_0 = true := by
  decide +kernel

theorem checked10_0 : stepCheck (tableFrame 10) source10_0 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_0
    indices10_0 indexed10_0

def source10_1 : List (List Nat) := [[3,11,6,12],[3,11,6,13],[3,11,6,14],[3,11,6,15],[3,11,6,16],[3,11,6,17],[3,11,6,18],[3,11,7,0],[3,11,7,1],[3,11,7,2],[3,11,7,3],[3,11,7,9],[3,11,8,4],[3,11,8,5],[3,11,8,6],[3,11,8,7],[3,11,8,8],[3,11,8,9],[3,11,8,10],[3,11,8,11],[3,11,8,12],[3,11,8,13],[3,11,8,14],[3,11,8,15]]

def indices10_1 : List (Nat × Nat) := [(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(28,28),(29,29),(30,30),(31,31),(32,33),(37,37),(38,38),(39,39),(40,40),(41,41),(42,43),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39)]

theorem indexed10_1 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_1 indices10_1 = true := by
  decide +kernel

theorem checked10_1 : stepCheck (tableFrame 10) source10_1 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_1
    indices10_1 indexed10_1

def source10_2 : List (List Nat) := [[3,11,8,16],[3,11,8,17]]

def indices10_2 : List (Nat × Nat) := [(40,40),(41,41)]

theorem indexed10_2 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_2 indices10_2 = true := by
  decide +kernel

theorem checked10_2 : stepCheck (tableFrame 10) source10_2 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_2
    indices10_2 indexed10_2

theorem check10 : stepCheck (tableFrame 10) prefixes10 prefixes11 = true := by
  have hs : prefixes10 = source10_0 ++ (source10_1 ++ (source10_2)) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked10_0 (And.intro checked10_1 (checked10_2))

theorem step10 (Q Z : List Nat) (he : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z :=
  transfer (tableFrame 10) prefixes10 prefixes11 Q Z (by decide)
    (by decide) (by decide) check10 hp he

def source11_0 : List (List Nat) := [[9,4,2,2],[9,4,2,3],[9,4,2,4],[9,4,2,5],[9,4,2,6],[9,4,2,7],[9,4,2,8],[9,4,2,10],[9,4,2,11],[9,5,6,5],[9,5,6,6],[9,5,6,7],[9,5,6,8],[9,5,6,10],[9,5,6,11],[9,5,6,12],[9,5,6,13],[9,5,6,14],[9,5,8,7],[9,5,8,8],[9,5,8,9],[9,5,8,10],[9,5,8,11],[9,5,8,12]]

def indices11_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_0 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_0 indices11_0 = true := by
  decide +kernel

theorem checked11_0 : stepCheck (tableFrame 11) source11_0 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_0
    indices11_0 indexed11_0

def source11_1 : List (List Nat) := [[9,5,8,13],[9,5,8,14],[9,5,8,15],[9,5,8,16],[9,5,9,7],[9,5,9,8],[9,5,9,9],[9,5,9,10],[9,5,9,16],[9,5,9,17],[9,5,10,9],[9,5,10,10],[9,5,10,11],[9,5,10,12],[9,5,10,13],[9,5,10,14],[9,5,10,15],[9,5,10,16],[9,5,10,17],[9,5,10,18]]

def indices11_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_1 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_1 indices11_1 = true := by
  decide +kernel

theorem checked11_1 : stepCheck (tableFrame 11) source11_1 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_1
    indices11_1 indexed11_1

theorem check11 : stepCheck (tableFrame 11) prefixes11 prefixes12 = true := by
  have hs : prefixes11 = source11_0 ++ source11_1 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked11_0 (checked11_1)

theorem step11 (Q Z : List Nat) (he : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z :=
  transfer (tableFrame 11) prefixes11 prefixes12 Q Z (by decide)
    (by decide) (by decide) check11 hp he

#print axioms step11
end N228RootPrefix173117
