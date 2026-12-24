import P196.N228RootPrefix173OddFourths.Data

namespace N228RootPrefix173OddFourths
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source4_0 : List (List Nat) := [[2,0,7,1,0],[2,0,7,1,1],[2,0,7,1,2],[2,0,7,1,3],[2,0,7,1,4],[2,0,7,1,5],[2,0,7,1,6],[2,0,7,1,7],[2,0,7,1,8],[2,0,7,1,9],[2,0,7,1,10],[2,0,7,1,11],[2,0,7,1,12],[2,0,7,1,13],[2,0,7,1,14],[2,0,7,1,15],[2,0,7,1,16],[2,0,7,1,17],[2,0,7,1,18],[2,0,7,2,9],[2,0,7,9,12],[2,0,7,9,13],[2,0,7,9,14],[2,0,7,9,15]]

def indices4_0 : List (Nat × Nat) := [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,11),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(20,21),(22,22),(23,23),(24,24),(25,25)]

theorem indexed4_0 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_0 indices4_0 = true := by
  decide +kernel

theorem checked4_0 : stepCheck (tableFrame 4) source4_0 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_0
    indices4_0 indexed4_0

def source4_1 : List (List Nat) := [[2,0,7,9,16],[2,0,7,9,17],[2,0,7,9,18],[2,0,7,10,0],[2,0,7,10,1],[2,0,7,10,2],[2,0,7,10,3],[2,0,7,10,4],[2,0,7,10,5],[2,0,7,10,6],[2,0,7,10,7],[2,0,7,10,8],[2,0,7,10,9],[2,0,7,11,10],[2,0,7,11,11],[2,0,7,11,12],[2,0,7,11,13],[2,0,7,11,14],[2,0,7,11,15],[2,0,7,11,16],[2,0,7,11,17]]

def indices4_1 : List (Nat × Nat) := [(26,26),(27,27),(28,28),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19)]

theorem indexed4_1 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_1 indices4_1 = true := by
  decide +kernel

theorem checked4_1 : stepCheck (tableFrame 4) source4_1 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_1
    indices4_1 indexed4_1

theorem check4 : stepCheck (tableFrame 4) prefixes4 prefixes5 = true := by
  have hs : prefixes4 = source4_0 ++ (source4_1) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked4_0 (checked4_1)

theorem step4 (Q Z : List Nat) (he : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 prefixes5 Q Z (by decide)
    (by decide) (by decide) check4 hp he

def source5_0 : List (List Nat) := [[3,2,7,8,0],[3,2,7,8,1],[3,2,7,8,2],[3,2,7,8,3],[3,2,7,8,4],[3,2,7,8,5],[3,2,7,8,6],[3,2,7,8,7],[3,2,7,8,8],[3,2,7,8,9],[3,2,7,8,10],[3,2,7,8,11],[3,2,7,9,3],[3,2,7,9,4],[3,2,7,9,5],[3,2,7,9,6],[3,2,7,9,7],[3,2,7,9,8],[3,2,7,9,9],[3,2,7,9,10],[3,2,7,9,11],[3,2,7,9,12],[3,2,7,17,2],[3,2,7,17,3]]

def indices5_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,23),(19,20),(21,22),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,43),(37,38),(39,40),(41,42),(44,45),(46,47)]

theorem indexed5_0 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_0 indices5_0 = true := by
  decide +kernel

theorem checked5_0 : stepCheck (tableFrame 5) source5_0 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_0
    indices5_0 indexed5_0

def source5_1 : List (List Nat) := [[3,2,7,17,4],[3,2,7,17,5],[3,2,7,17,6],[3,2,7,17,7],[3,2,7,17,8]]

def indices5_1 : List (Nat × Nat) := [(48,49),(50,51),(52,53),(54,55),(56,57)]

theorem indexed5_1 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_1 indices5_1 = true := by
  decide +kernel

theorem checked5_1 : stepCheck (tableFrame 5) source5_1 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_1
    indices5_1 indexed5_1

theorem check5 : stepCheck (tableFrame 5) prefixes5 prefixes6 = true := by
  have hs : prefixes5 = source5_0 ++ (source5_1) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked5_0 (checked5_1)

theorem step5 (Q Z : List Nat) (he : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  transfer (tableFrame 5) prefixes5 prefixes6 Q Z (by decide)
    (by decide) (by decide) check5 hp he

def source6_0 : List (List Nat) := [[7,4,14,16,0],[7,4,14,16,1],[7,4,14,16,2],[7,4,14,16,3],[7,4,14,16,4],[7,4,14,16,5],[7,4,14,16,6],[7,4,14,16,7],[7,4,14,16,8],[7,4,14,16,9],[7,4,14,16,10],[7,4,14,16,11],[7,4,14,16,12],[7,4,14,16,13],[7,4,14,16,14],[7,4,14,16,15],[7,4,14,16,16],[7,4,14,16,17],[7,4,14,16,18],[7,4,14,17,0],[7,4,14,17,1],[7,4,14,17,2],[7,4,14,17,3],[7,4,14,17,9]]

def indices6_0 : List (Nat × Nat) := [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(12,12),(13,13),(14,14),(15,15),(11,12)]

theorem indexed6_0 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_0 indices6_0 = true := by
  decide +kernel

theorem checked6_0 : stepCheck (tableFrame 6) source6_0 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_0
    indices6_0 indexed6_0

def source6_1 : List (List Nat) := [[7,4,14,18,6],[7,4,14,18,7],[7,4,14,18,8],[7,4,14,18,9],[7,4,14,18,10],[7,4,14,18,11],[7,4,14,18,12],[7,4,14,18,13],[7,4,14,18,14],[7,4,14,18,15],[7,4,14,18,16],[7,4,14,18,17],[7,4,14,18,18],[7,4,15,9,0],[7,4,15,9,1],[7,4,15,9,2],[7,4,15,9,3],[7,4,15,9,4],[7,4,15,9,5],[7,4,15,9,9],[7,4,15,14,5],[7,4,15,14,6],[7,4,15,14,7],[7,4,15,14,8]]

def indices6_1 : List (Nat × Nat) := [(23,23),(24,24),(25,25),(16,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(28,28),(29,29),(30,30),(31,31),(32,32),(33,33),(27,34),(41,41),(42,42),(43,43),(44,44)]

theorem indexed6_1 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_1 indices6_1 = true := by
  decide +kernel

theorem checked6_1 : stepCheck (tableFrame 6) source6_1 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_1
    indices6_1 indexed6_1

def source6_2 : List (List Nat) := [[7,4,15,14,9],[7,4,15,14,10],[7,4,15,14,11],[7,4,15,14,12],[7,4,15,14,13],[7,4,15,14,14],[7,4,15,14,15],[7,4,15,14,16],[7,4,15,14,17],[7,4,15,14,18]]

def indices6_2 : List (Nat × Nat) := [(35,36),(37,37),(38,38),(39,39),(40,40),(41,41),(42,42),(43,43),(44,44),(45,45)]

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

def source7_0 : List (List Nat) := [[8,11,9,12,6],[8,11,9,12,7],[8,11,9,12,8],[8,11,9,12,9],[8,11,9,12,10],[8,11,9,12,11],[8,11,9,12,12],[8,11,9,12,13],[8,11,9,12,14],[8,11,9,12,15],[8,11,9,12,16],[8,11,9,13,7],[8,11,9,13,8],[8,11,9,13,9],[8,11,9,13,10],[8,11,9,13,11],[8,11,9,14,8],[8,11,9,14,9],[8,11,9,14,10],[8,11,9,14,11],[8,11,9,14,12],[8,11,9,14,13],[8,11,9,14,14],[8,11,9,14,15]]

def indices7_0 : List (Nat × Nat) := [(1,2),(3,4),(5,6),(0,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(23,24),(25,26),(22,27),(28,29),(30,31),(33,34),(32,35),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47)]

theorem indexed7_0 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_0 indices7_0 = true := by
  decide +kernel

theorem checked7_0 : stepCheck (tableFrame 7) source7_0 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_0
    indices7_0 indexed7_0

def source7_1 : List (List Nat) := [[8,11,9,14,16],[8,11,9,14,17],[8,11,9,14,18],[8,11,10,5,9],[8,11,10,5,10],[8,11,10,5,11],[8,11,10,5,12],[8,11,10,5,13],[8,11,10,5,14],[8,11,10,5,15],[8,11,10,6,0],[8,11,10,11,4],[8,11,10,11,5],[8,11,10,11,6],[8,11,10,11,7],[8,11,10,11,8],[8,11,10,11,9],[8,11,10,11,10],[8,11,10,11,11],[8,11,10,11,12],[8,11,10,11,13],[8,11,10,11,14]]

def indices7_1 : List (Nat × Nat) := [(48,49),(50,51),(52,53),(54,64),(55,56),(57,58),(59,60),(61,62),(63,64),(65,66),(67,68),(69,70),(71,72),(73,74),(75,76),(77,78),(69,79),(80,81),(82,83),(84,85),(86,87),(88,89)]

theorem indexed7_1 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_1 indices7_1 = true := by
  decide +kernel

theorem checked7_1 : stepCheck (tableFrame 7) source7_1 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_1
    indices7_1 indexed7_1

theorem check7 : stepCheck (tableFrame 7) prefixes7 prefixes8 = true := by
  have hs : prefixes7 = source7_0 ++ (source7_1) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked7_0 (checked7_1)

theorem step7 (Q Z : List Nat) (he : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z :=
  transfer (tableFrame 7) prefixes7 prefixes8 Q Z (by decide)
    (by decide) (by decide) check7 hp he

#print axioms step7
end N228RootPrefix173OddFourths
