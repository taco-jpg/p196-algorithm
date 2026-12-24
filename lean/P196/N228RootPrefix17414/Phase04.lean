import P196.N228RootPrefix17414.Phase00

namespace N228RootPrefix17414
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def source4_0 : List (List Nat) := [[2,4,10,17],[2,4,10,18],[2,4,11,1],[2,4,11,2],[2,4,11,3],[2,4,11,4],[2,4,11,5],[2,4,11,6],[2,4,11,7],[2,4,11,8],[2,4,11,9],[2,4,11,10],[2,4,11,11],[2,4,11,12],[2,4,11,13],[2,4,11,14],[2,4,11,15],[2,4,11,16],[2,4,11,17],[2,4,11,18],[2,4,12,0],[2,5,13,0],[2,5,13,1],[2,5,13,2]]

private def indices4_0 : List (Nat × Nat) := [(0,0),(1,1),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(2,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(15,15),(16,16),(17,17)]

private theorem indexed4_0 :
    N228IndexedPrefixCertificate.check (tableFrame 4) prefixes5
      source4_0 indices4_0 = true := by
  decide +kernel

private theorem piece4_0 :
    stepCheck (tableFrame 4) source4_0 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4)
    prefixes5 source4_0 indices4_0 indexed4_0

private def source4_1 : List (List Nat) := [[2,5,13,3],[2,5,13,4],[2,5,13,5],[2,5,13,6],[2,5,13,7],[2,5,13,8],[2,5,13,9],[2,5,13,10],[2,5,13,11],[2,5,13,12],[2,5,13,13],[2,5,13,14],[2,5,13,15],[2,5,13,16],[2,5,13,17],[2,5,13,18],[2,5,14,0],[2,5,14,1],[2,5,14,9]]

private def indices4_1 : List (Nat × Nat) := [(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(14,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(26,26),(27,27),(25,26)]

private theorem indexed4_1 :
    N228IndexedPrefixCertificate.check (tableFrame 4) prefixes5
      source4_1 indices4_1 = true := by
  decide +kernel

private theorem piece4_1 :
    stepCheck (tableFrame 4) source4_1 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4)
    prefixes5 source4_1 indices4_1 indexed4_1

theorem checked4 : stepCheck (tableFrame 4) prefixes4 prefixes5 = true := by
  change stepCheck (tableFrame 4) (source4_0 ++ source4_1) prefixes5 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro piece4_0 piece4_1)

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 prefixes5 Q Z
    (by decide) (by decide) (by decide) checked4 hp hE

private def source5_0 : List (List Nat) := [[3,6,5,9],[3,6,5,10],[3,6,6,1],[3,6,6,2],[3,6,6,3],[3,6,6,4],[3,6,6,5],[3,6,6,6],[3,6,6,7],[3,6,6,8],[3,6,6,9],[3,6,6,10],[3,6,6,11],[3,6,7,3],[3,7,9,3],[3,7,9,4],[3,7,9,5],[3,7,9,6],[3,7,9,7],[3,7,9,8],[3,7,9,9],[3,7,9,10],[3,7,9,11],[3,7,9,12]]

private def indices5_0 : List (Nat × Nat) := [(0,3),(1,2),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,25),(21,22),(23,24),(26,27),(28,29),(30,31),(32,33),(34,35),(36,37),(38,39),(40,55),(47,48),(49,50),(51,52)]

private theorem indexed5_0 :
    N228IndexedPrefixCertificate.check (tableFrame 5) prefixes6
      source5_0 indices5_0 = true := by
  decide +kernel

private theorem piece5_0 :
    stepCheck (tableFrame 5) source5_0 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5)
    prefixes6 source5_0 indices5_0 indexed5_0

private def source5_1 : List (List Nat) := [[3,7,9,13],[3,7,10,4],[3,7,10,5],[3,7,10,6]]

private def indices5_1 : List (Nat × Nat) := [(53,54),(41,42),(43,44),(45,46)]

private theorem indexed5_1 :
    N228IndexedPrefixCertificate.check (tableFrame 5) prefixes6
      source5_1 indices5_1 = true := by
  decide +kernel

private theorem piece5_1 :
    stepCheck (tableFrame 5) source5_1 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5)
    prefixes6 source5_1 indices5_1 indexed5_1

theorem checked5 : stepCheck (tableFrame 5) prefixes5 prefixes6 = true := by
  change stepCheck (tableFrame 5) (source5_0 ++ source5_1) prefixes6 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro piece5_0 piece5_1)

theorem step5 (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  transfer (tableFrame 5) prefixes5 prefixes6 Q Z
    (by decide) (by decide) (by decide) checked5 hp hE

private def source6_0 : List (List Nat) := [[7,12,10,18],[7,12,11,0],[7,12,11,1],[7,12,11,9],[7,12,12,2],[7,12,12,3],[7,12,12,4],[7,12,12,5],[7,12,12,6],[7,12,12,7],[7,12,12,8],[7,12,12,9],[7,12,12,10],[7,12,12,11],[7,12,12,12],[7,12,12,13],[7,12,12,14],[7,12,12,15],[7,12,12,16],[7,12,12,17],[7,12,12,18],[7,12,13,0],[7,12,13,1],[7,12,13,2]]

private def indices6_0 : List (Nat × Nat) := [(0,0),(2,2),(3,3),(1,2),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(4,5),(6,6),(7,7),(8,8),(9,9),(10,10),(11,11),(12,12),(13,13),(14,14),(16,16),(17,17),(18,18)]

private theorem indexed6_0 :
    N228IndexedPrefixCertificate.check (tableFrame 6) prefixes7
      source6_0 indices6_0 = true := by
  decide +kernel

private theorem piece6_0 :
    stepCheck (tableFrame 6) source6_0 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6)
    prefixes7 source6_0 indices6_0 indexed6_0

private def source6_1 : List (List Nat) := [[7,12,13,3],[7,12,13,9],[7,12,14,6],[7,12,14,7],[7,14,18,6],[7,14,18,7],[7,14,18,8],[7,14,18,9],[7,14,18,10],[7,14,18,11],[7,14,18,12],[7,14,18,13],[7,14,18,14],[7,14,18,15],[7,14,18,16],[7,14,18,17],[7,14,18,18],[7,15,0,9],[7,15,0,10],[7,15,0,11],[7,15,0,12],[7,15,0,13],[7,15,0,14],[7,15,9,0]]

private def indices6_1 : List (Nat × Nat) := [(19,19),(15,16),(20,20),(21,21),(29,29),(30,30),(31,31),(22,23),(24,24),(25,25),(26,26),(27,27),(28,28),(29,29),(30,30),(31,31),(32,32),(48,49),(43,43),(44,44),(45,45),(46,46),(47,47),(34,34)]

private theorem indexed6_1 :
    N228IndexedPrefixCertificate.check (tableFrame 6) prefixes7
      source6_1 indices6_1 = true := by
  decide +kernel

private theorem piece6_1 :
    stepCheck (tableFrame 6) source6_1 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6)
    prefixes7 source6_1 indices6_1 indexed6_1

private def source6_2 : List (List Nat) := [[7,15,9,1],[7,15,9,2],[7,15,9,3],[7,15,9,4],[7,15,9,5],[7,15,9,6],[7,15,9,7],[7,15,9,9]]

private def indices6_2 : List (Nat × Nat) := [(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,41),(33,42)]

private theorem indexed6_2 :
    N228IndexedPrefixCertificate.check (tableFrame 6) prefixes7
      source6_2 indices6_2 = true := by
  decide +kernel

private theorem piece6_2 :
    stepCheck (tableFrame 6) source6_2 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6)
    prefixes7 source6_2 indices6_2 indexed6_2

theorem checked6 : stepCheck (tableFrame 6) prefixes6 prefixes7 = true := by
  change stepCheck (tableFrame 6) ((source6_0 ++ source6_1) ++ source6_2) prefixes7 = true
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using (And.intro (And.intro piece6_0 piece6_1) piece6_2)

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  transfer (tableFrame 6) prefixes6 prefixes7 Q Z
    (by decide) (by decide) (by decide) checked6 hp hE

#print axioms checked4
#print axioms checked5
#print axioms checked6
end N228RootPrefix17414
