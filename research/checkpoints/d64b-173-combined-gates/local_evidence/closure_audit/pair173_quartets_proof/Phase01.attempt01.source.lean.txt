import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source1_0 : List (List Nat) := [[12,11,4,0],[12,11,4,1],[12,11,4,2],[12,11,4,3],[12,11,4,4],[12,11,4,10],[12,11,4,11],[12,11,5,1],[12,11,5,2],[12,11,5,3],[12,11,5,4],[12,11,5,5],[12,11,5,6],[12,11,5,7],[12,11,5,8],[12,11,5,9],[12,11,5,10],[12,11,5,11],[12,11,5,12],[12,11,6,2],[12,11,6,3],[12,11,6,4],[12,11,6,5],[12,11,6,6],[12,11,6,7],[12,11,6,8],[12,11,6,9],[12,11,6,10],[12,11,6,11],[12,11,6,12],[12,11,6,13],[12,11,7,3]]

def indices1_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(20,21),(22,23),(24,25),(26,27),(28,29),(30,37),(31,32),(33,34),(35,36),(38,39),(40,41),(42,43),(44,45),(46,47),(48,49),(50,51),(52,61),(53,54),(55,56),(57,58),(59,60),(62,63)]

theorem indexed1_0 : N228IndexedPrefixCertificate.check
    (tableFrame 1) prefixes2 source1_0 indices1_0 = true := by
  decide +kernel

theorem checked1_0 : stepCheck (tableFrame 1) source1_0 prefixes2 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 1) prefixes2 source1_0
    indices1_0 indexed1_0

def source1_1 : List (List Nat) := [[12,11,7,4],[12,11,7,5],[12,11,7,6],[12,11,7,7],[12,11,7,8],[12,11,7,9],[12,11,7,10],[12,11,7,11],[12,11,7,12],[12,11,7,13],[12,11,7,14],[12,11,8,9],[12,11,8,10],[12,11,8,11],[12,11,8,12],[12,11,8,13],[12,11,8,14],[12,11,8,15],[12,11,9,9],[12,11,9,10],[12,11,9,11],[12,11,9,12],[12,11,9,13],[12,11,9,14],[12,11,9,15],[12,11,9,16],[12,11,10,8],[12,11,10,9],[12,11,10,10],[12,11,10,11],[12,11,10,12],[12,11,10,13]]

def indices1_1 : List (Nat × Nat) := [(64,65),(66,67),(68,69),(70,71),(72,73),(74,84),(75,76),(77,78),(79,80),(81,82),(83,84),(85,95),(86,87),(88,89),(90,91),(92,93),(94,95),(96,97),(9,98),(99,100),(101,102),(103,104),(105,106),(107,108),(109,110),(111,112),(114,115),(113,116),(117,118),(119,120),(121,122),(123,124)]

theorem indexed1_1 : N228IndexedPrefixCertificate.check
    (tableFrame 1) prefixes2 source1_1 indices1_1 = true := by
  decide +kernel

theorem checked1_1 : stepCheck (tableFrame 1) source1_1 prefixes2 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 1) prefixes2 source1_1
    indices1_1 indexed1_1

def source1_2 : List (List Nat) := [[12,11,10,14],[12,11,10,15],[12,11,10,16],[12,11,10,17],[12,11,11,7],[12,11,11,8],[12,11,11,9],[12,11,11,10],[12,11,11,11],[12,11,11,12],[12,11,11,13],[12,11,11,14],[12,11,11,15],[12,11,11,16],[12,11,11,17],[12,11,11,18],[12,11,12,8],[12,11,12,9],[12,11,12,10],[12,11,12,11],[12,11,12,12],[12,11,12,13],[12,11,12,14],[12,11,12,15],[12,11,12,16],[12,11,12,17],[12,11,12,18],[12,11,13,0],[12,11,13,1],[12,11,13,2],[12,11,13,3],[12,11,13,4]]

def indices1_2 : List (Nat × Nat) := [(125,126),(127,128),(129,130),(131,132),(134,135),(136,137),(133,138),(139,140),(141,142),(143,144),(145,146),(147,148),(149,150),(151,152),(153,154),(155,156),(158,159),(157,160),(161,162),(163,164),(165,166),(167,168),(169,170),(171,172),(173,174),(175,176),(177,178),(179,180),(181,182),(183,184),(185,186),(187,188)]

theorem indexed1_2 : N228IndexedPrefixCertificate.check
    (tableFrame 1) prefixes2 source1_2 indices1_2 = true := by
  decide +kernel

theorem checked1_2 : stepCheck (tableFrame 1) source1_2 prefixes2 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 1) prefixes2 source1_2
    indices1_2 indexed1_2

def source1_3 : List (List Nat) := [[12,11,13,5],[12,11,13,6],[12,11,13,7],[12,11,13,8],[12,11,13,9]]

def indices1_3 : List (Nat × Nat) := [(189,190),(191,192),(193,194),(195,196),(187,197)]

theorem indexed1_3 : N228IndexedPrefixCertificate.check
    (tableFrame 1) prefixes2 source1_3 indices1_3 = true := by
  decide +kernel

theorem checked1_3 : stepCheck (tableFrame 1) source1_3 prefixes2 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 1) prefixes2 source1_3
    indices1_3 indexed1_3

theorem check1 : stepCheck (tableFrame 1) prefixes1 prefixes2 = true := by
  have hs : prefixes1 = source1_0 ++ source1_1 ++ source1_2 ++ source1_3 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (checked1_0) checked1_1) checked1_2) checked1_3

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  transfer (tableFrame 1) prefixes1 prefixes2 Q Z (by decide)
    (by decide) (by decide) check1 hp hE

#print axioms step1
end N228RootPrefix173Third
