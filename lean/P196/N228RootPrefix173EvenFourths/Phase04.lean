import P196.N228RootPrefix173EvenFourths.Data

namespace N228RootPrefix173EvenFourths
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source4_0 : List (List Nat) := [[2,0,7,5,4],[2,0,7,5,5],[2,0,7,5,6],[2,0,7,5,7],[2,0,7,5,8],[2,0,7,5,9],[2,0,7,5,10],[2,0,7,5,11],[2,0,7,5,12],[2,0,7,5,13],[2,0,7,5,14],[2,0,7,5,15],[2,0,7,6,2],[2,0,7,6,3],[2,0,7,14,0],[2,0,7,14,1],[2,0,7,14,2],[2,0,7,14,3],[2,0,7,14,4],[2,0,7,14,5],[2,0,7,14,6],[2,0,7,14,7],[2,0,7,14,8],[2,0,7,14,9]]

def indices4_0 : List (Nat × Nat) := [(5,5),(6,6),(7,7),(8,8),(9,9),(10,11),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(12,12),(13,13),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1)]

theorem indexed4_0 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_0 indices4_0 = true := by
  decide +kernel

theorem checked4_0 : stepCheck (tableFrame 4) source4_0 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_0
    indices4_0 indexed4_0

def source4_1 : List (List Nat) := [[2,0,7,14,10],[2,0,7,14,11],[2,0,7,14,12],[2,0,7,14,13],[2,0,7,15,14],[2,0,7,15,15],[2,0,7,15,16],[2,0,7,15,17],[2,0,7,15,18],[2,0,7,16,9]]

def indices4_1 : List (Nat × Nat) := [(2,2),(3,3),(4,4),(5,5),(14,14),(15,15),(16,16),(17,17),(18,18),(19,20)]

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

def source5_0 : List (List Nat) := [[3,2,7,12,4],[3,2,7,12,5],[3,2,7,12,6],[3,2,7,12,7],[3,2,7,12,8],[3,2,7,12,9],[3,2,7,12,10],[3,2,7,12,11],[3,2,7,12,12],[3,2,7,12,13],[3,2,7,12,14],[3,2,7,12,15],[3,2,7,13,8],[3,2,7,13,9],[3,2,7,13,11],[3,2,7,13,12],[3,2,7,13,13],[3,2,7,13,14],[3,2,7,13,15],[3,2,7,14,6],[3,2,7,14,7]]

def indices5_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(0,10),(11,12),(13,14),(15,16),(17,18),(19,20),(21,22),(24,25),(23,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,40)]

theorem indexed5_0 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_0 indices5_0 = true := by
  decide +kernel

theorem checked5_0 : stepCheck (tableFrame 5) source5_0 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_0
    indices5_0 indexed5_0

theorem check5 : stepCheck (tableFrame 5) prefixes5 prefixes6 = true := by
  have hs : prefixes5 = source5_0 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    checked5_0

theorem step5 (Q Z : List Nat) (he : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  transfer (tableFrame 5) prefixes5 prefixes6 Q Z (by decide)
    (by decide) (by decide) check5 hp he

def source6_0 : List (List Nat) := [[7,4,15,4,9],[7,4,15,4,10],[7,4,15,4,11],[7,4,15,4,12],[7,4,15,4,13],[7,4,15,4,14],[7,4,15,4,15],[7,4,15,4,16],[7,4,15,4,17],[7,4,15,4,18],[7,4,15,5,0],[7,4,15,5,1],[7,4,15,5,2],[7,4,15,5,3],[7,4,15,5,4],[7,4,15,5,5],[7,4,15,5,6],[7,4,15,5,7],[7,4,15,5,8],[7,4,15,5,9],[7,4,15,5,10],[7,4,15,5,11],[7,4,15,5,12],[7,4,15,6,9]]

def indices6_0 : List (Nat × Nat) := [(8,9),(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(10,10),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,20),(11,11),(12,12),(13,13),(22,23)]

theorem indexed6_0 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_0 indices6_0 = true := by
  decide +kernel

theorem checked6_0 : stepCheck (tableFrame 6) source6_0 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_0
    indices6_0 indexed6_0

def source6_1 : List (List Nat) := [[7,4,15,6,17],[7,4,15,6,18],[7,4,15,7,0],[7,4,15,7,3],[7,4,15,7,4],[7,4,15,7,5],[7,4,15,7,6],[7,4,15,7,7],[7,4,15,7,8],[7,4,15,7,9],[7,4,15,7,10],[7,4,15,7,11],[7,4,15,7,12],[7,4,15,8,13],[7,4,15,8,14],[7,4,15,8,15],[7,4,15,8,16]]

def indices6_1 : List (Nat × Nat) := [(21,21),(22,22),(24,24),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(33,34),(25,25),(26,26),(27,27),(35,35),(36,36),(37,37),(38,38)]

theorem indexed6_1 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_1 indices6_1 = true := by
  decide +kernel

theorem checked6_1 : stepCheck (tableFrame 6) source6_1 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_1
    indices6_1 indexed6_1

theorem check6 : stepCheck (tableFrame 6) prefixes6 prefixes7 = true := by
  have hs : prefixes6 = source6_0 ++ (source6_1) := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro checked6_0 (checked6_1)

theorem step6 (Q Z : List Nat) (he : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  transfer (tableFrame 6) prefixes6 prefixes7 Q Z (by decide)
    (by decide) (by decide) check6 hp he

def source7_0 : List (List Nat) := [[8,11,10,10,5],[8,11,10,10,6],[8,11,10,10,7],[8,11,10,10,8],[8,11,10,10,9],[8,11,10,10,10],[8,11,10,10,11],[8,11,10,10,12],[8,11,10,10,13],[8,11,10,10,14],[8,11,10,11,5],[8,11,10,11,6],[8,11,10,11,7],[8,11,10,11,8],[8,11,10,11,9],[8,11,10,11,10],[8,11,10,11,11],[8,11,10,11,12],[8,11,10,11,13],[8,11,10,11,14],[8,11,10,11,15],[8,11,10,12,14],[8,11,10,12,15],[8,11,10,12,16]]

def indices7_0 : List (Nat × Nat) := [(1,2),(3,4),(5,6),(7,8),(0,9),(10,11),(12,13),(14,15),(16,17),(18,19),(21,22),(23,24),(25,26),(27,28),(20,29),(30,31),(32,33),(34,35),(36,37),(38,39),(40,41),(42,43),(44,45),(46,47)]

theorem indexed7_0 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_0 indices7_0 = true := by
  decide +kernel

theorem checked7_0 : stepCheck (tableFrame 7) source7_0 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_0
    indices7_0 indexed7_0

def source7_1 : List (List Nat) := [[8,11,10,13,7],[8,11,10,13,8],[8,11,10,13,9],[8,11,10,13,10],[8,11,10,13,11],[8,11,10,13,12],[8,11,10,13,13],[8,11,10,13,14],[8,11,10,13,15],[8,11,10,13,16],[8,11,10,13,17],[8,11,10,14,12],[8,11,10,14,13],[8,11,10,14,14],[8,11,10,14,15]]

def indices7_1 : List (Nat × Nat) := [(49,50),(51,52),(48,53),(54,55),(56,57),(58,59),(60,61),(62,63),(64,65),(66,67),(68,69),(70,71),(72,73),(74,75),(76,77)]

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
end N228RootPrefix173EvenFourths
