import P196.N228RootPrefix173117.Data

namespace N228RootPrefix173117
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source4_0 : List (List Nat) := [[1,9,9,0,18],[1,9,9,1,0],[1,9,9,1,1],[1,9,9,1,2],[1,9,9,1,3],[1,9,9,1,4],[1,9,9,1,5],[1,9,9,1,6],[1,9,9,1,7],[1,9,9,1,8],[1,9,9,1,9],[1,9,9,1,10],[1,9,9,1,11],[1,9,9,1,12],[1,9,9,1,13],[1,9,9,1,14],[1,9,9,1,15],[1,9,9,1,16],[1,9,9,1,17],[1,9,9,2,0],[1,9,9,2,1],[1,9,9,2,2],[1,9,9,2,3],[1,9,9,2,4]]

def indices4_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,11),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(12,12),(13,13),(14,14),(15,15),(16,16)]

theorem indexed4_0 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_0 indices4_0 = true := by
  decide +kernel

theorem checked4_0 : stepCheck (tableFrame 4) source4_0 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_0
    indices4_0 indexed4_0

def source4_1 : List (List Nat) := [[1,9,9,2,5],[1,9,9,2,6],[1,9,9,2,7],[1,9,9,2,8],[1,9,9,2,9],[1,9,9,2,10],[1,9,9,2,11],[1,9,9,2,12],[1,9,9,2,13],[2,0,7,18,8],[2,0,7,18,9],[2,0,7,18,10],[2,0,7,18,11],[2,0,7,18,12],[2,0,7,18,13],[2,0,7,18,14],[2,0,7,18,15],[2,0,7,18,16],[2,0,7,18,17]]

def indices4_1 : List (Nat × Nat) := [(17,17),(18,18),(19,19),(20,20),(21,22),(13,13),(14,14),(15,15),(16,16),(32,32),(23,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32)]

theorem indexed4_1 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_1 indices4_1 = true := by
  decide +kernel

theorem checked4_1 : stepCheck (tableFrame 4) source4_1 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_1
    indices4_1 indexed4_1

theorem check4 : stepCheck (tableFrame 4) prefixes4 prefixes5 = true := by
  have hs : prefixes4 = source4_0 ++ source4_1 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked4_0 (checked4_1)

theorem step4 (Q Z : List Nat) (he : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 prefixes5 Q Z (by decide)
    (by decide) (by decide) check4 hp he

def source5_0 : List (List Nat) := [[2,10,18,9,9],[2,10,18,10,1],[2,10,18,10,2],[2,10,18,10,3],[2,10,18,10,4],[2,10,18,10,5],[2,10,18,10,6],[2,10,18,10,7],[2,10,18,10,8],[2,10,18,10,9],[2,10,18,10,10],[2,10,18,10,11],[2,10,18,11,2],[2,10,18,11,3],[2,10,18,11,4],[2,10,18,11,5],[2,10,18,11,6],[2,10,18,11,7],[2,10,18,11,8],[2,10,18,11,9],[2,10,18,11,10],[2,10,18,11,11],[2,10,18,11,12],[3,2,7,16,8]]

def indices5_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(8,18),(19,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(27,37),(38,39),(40,41),(42,43),(45,46)]

theorem indexed5_0 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_0 indices5_0 = true := by
  decide +kernel

theorem checked5_0 : stepCheck (tableFrame 5) source5_0 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_0
    indices5_0 indexed5_0

def source5_1 : List (List Nat) := [[3,2,7,16,9],[3,2,7,16,10],[3,2,7,16,11],[3,2,7,16,12],[3,2,7,16,13],[3,2,7,16,14],[3,2,7,16,15],[3,2,7,16,16],[3,2,7,16,17]]

def indices5_1 : List (Nat × Nat) := [(44,47),(48,49),(50,51),(52,53),(54,55),(56,57),(58,59),(60,61),(62,63)]

theorem indexed5_1 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_1 indices5_1 = true := by
  decide +kernel

theorem checked5_1 : stepCheck (tableFrame 5) source5_1 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_1
    indices5_1 indexed5_1

theorem check5 : stepCheck (tableFrame 5) prefixes5 prefixes6 = true := by
  have hs : prefixes5 = source5_0 ++ source5_1 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked5_0 (checked5_1)

theorem step5 (Q Z : List Nat) (he : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  transfer (tableFrame 5) prefixes5 prefixes6 Q Z (by decide)
    (by decide) (by decide) check5 hp he

def source6_0 : List (List Nat) := [[6,1,17,9,9],[6,1,18,0,0],[6,1,18,1,3],[6,1,18,1,4],[6,1,18,1,5],[6,1,18,1,6],[6,1,18,1,7],[6,1,18,1,8],[6,1,18,1,9],[6,1,18,1,10],[6,1,18,1,11],[6,1,18,1,12],[6,1,18,1,13],[6,1,18,1,14],[6,1,18,1,15],[6,1,18,1,16],[6,1,18,1,17],[6,1,18,1,18],[6,1,18,2,0],[6,1,18,2,1],[6,1,18,2,2],[6,1,18,2,3],[6,1,18,2,4],[6,1,18,3,5]]

def indices6_0 : List (Nat × Nat) := [(0,1),(2,2),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,12),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(13,13),(14,14),(15,15),(16,16),(17,17),(22,22)]

theorem indexed6_0 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_0 indices6_0 = true := by
  decide +kernel

theorem checked6_0 : stepCheck (tableFrame 6) source6_0 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_0
    indices6_0 indexed6_0

def source6_1 : List (List Nat) := [[6,1,18,3,6],[6,1,18,3,7],[6,1,18,3,8],[6,1,18,3,9],[6,1,18,3,10],[6,1,18,3,11],[6,1,18,3,12],[6,1,18,3,13],[6,1,18,3,14],[6,1,18,3,15],[6,1,18,3,16],[6,1,18,3,17],[6,1,18,3,18],[6,1,18,4,0],[6,1,18,4,1],[6,1,18,4,2],[6,1,18,4,3],[6,1,18,4,4],[6,1,18,4,5],[6,1,18,4,6],[7,4,15,12,9],[7,4,15,12,17],[7,4,15,12,18],[7,4,15,13,0]]

def indices6_1 : List (Nat × Nat) := [(23,23),(24,24),(25,25),(26,27),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(34,34),(35,36),(37,37),(38,38),(40,40)]

theorem indexed6_1 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_1 indices6_1 = true := by
  decide +kernel

theorem checked6_1 : stepCheck (tableFrame 6) source6_1 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_1
    indices6_1 indexed6_1

def source6_2 : List (List Nat) := [[7,4,15,13,1],[7,4,15,13,2],[7,4,15,13,3],[7,4,15,13,4],[7,4,15,13,5],[7,4,15,13,6],[7,4,15,13,7],[7,4,15,13,8],[7,4,15,13,9],[7,4,15,13,10],[7,4,15,13,11],[7,4,15,13,12],[7,4,15,13,13],[7,4,15,13,14],[7,4,15,13,15],[7,4,15,13,16]]

def indices6_2 : List (Nat × Nat) := [(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47),(48,48),(39,40),(41,41),(42,42),(43,43),(44,44),(45,45),(46,46),(47,47)]

theorem indexed6_2 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_2 indices6_2 = true := by
  decide +kernel

theorem checked6_2 : stepCheck (tableFrame 6) source6_2 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_2
    indices6_2 indexed6_2

theorem check6 : stepCheck (tableFrame 6) prefixes6 prefixes7 = true := by
  have hs : prefixes6 = source6_0 ++ (source6_1 ++ (source6_2)) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked6_0 (And.intro checked6_1 (checked6_2))

theorem step6 (Q Z : List Nat) (he : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  transfer (tableFrame 6) prefixes6 prefixes7 Q Z (by decide)
    (by decide) (by decide) check6 hp he

def source7_0 : List (List Nat) := [[7,7,9,7,9],[7,7,9,8,0],[7,7,10,9,0],[7,7,10,10,2],[7,7,10,10,3],[7,7,10,10,4],[7,7,10,10,5],[7,7,10,10,6],[7,7,10,10,7],[7,7,10,10,8],[7,7,10,10,9],[7,7,10,10,10],[7,7,10,10,11],[7,7,10,11,2],[7,7,10,11,3],[7,7,10,11,4],[7,7,10,11,5],[7,7,10,11,6],[7,7,10,12,4],[7,7,10,12,5],[7,7,10,12,6],[7,7,10,12,7],[7,7,10,12,8],[7,7,10,12,9]]

def indices7_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed7_0 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_0 indices7_0 = true := by
  decide +kernel

theorem checked7_0 : stepCheck (tableFrame 7) source7_0 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_0
    indices7_0 indexed7_0

def source7_1 : List (List Nat) := [[7,7,10,12,10],[7,7,10,12,11],[7,7,10,12,12],[7,7,10,12,13],[7,7,10,13,4],[7,7,10,13,5],[7,7,10,13,6],[7,7,10,13,7],[7,7,10,13,8],[7,7,10,13,9],[7,7,10,13,10],[8,11,10,9,2],[8,11,10,9,3],[8,11,10,9,11],[8,11,10,9,12],[8,11,10,10,3],[8,11,10,10,4],[8,11,10,10,5],[8,11,10,10,6],[8,11,10,10,7],[8,11,10,10,8],[8,11,10,10,9],[8,11,10,10,10],[8,11,10,10,11]]

def indices7_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(10,20),(21,22),(23,24)]

theorem indexed7_1 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_1 indices7_1 = true := by
  decide +kernel

theorem checked7_1 : stepCheck (tableFrame 7) source7_1 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_1
    indices7_1 indexed7_1

def source7_2 : List (List Nat) := [[8,11,10,10,12]]

def indices7_2 : List (Nat × Nat) := [(25,26)]

theorem indexed7_2 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_2 indices7_2 = true := by
  decide +kernel

theorem checked7_2 : stepCheck (tableFrame 7) source7_2 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_2
    indices7_2 indexed7_2

theorem check7 : stepCheck (tableFrame 7) prefixes7 prefixes8 = true := by
  have hs : prefixes7 = source7_0 ++ (source7_1 ++ (source7_2)) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked7_0 (And.intro checked7_1 (checked7_2))

theorem step7 (Q Z : List Nat) (he : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z :=
  transfer (tableFrame 7) prefixes7 prefixes8 Q Z (by decide)
    (by decide) (by decide) check7 hp he

#print axioms step7
end N228RootPrefix173117
