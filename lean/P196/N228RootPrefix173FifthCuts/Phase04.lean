import P196.N228RootPrefix173FifthCuts.Data
import P196.N228RootPrefix173OddFourths.Phase04

namespace N228RootPrefix173FifthCuts
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source4_0 : List (List Nat) := [[2,0,7,4,9,2],[2,0,7,4,9,3],[2,0,7,4,9,4],[2,0,7,4,9,5],[2,0,7,4,9,6],[2,0,7,4,9,7],[2,0,7,4,9,8],[2,0,7,4,9,9],[2,0,7,4,9,10],[2,0,7,4,9,11],[2,0,7,4,9,12],[2,0,7,4,9,13],[2,0,7,11,18,8],[2,0,7,11,18,9],[2,0,7,11,18,10],[2,0,7,11,18,11],[2,0,7,11,18,12],[2,0,7,11,18,13],[2,0,7,12,9,4],[2,0,7,12,9,5],[2,0,7,12,9,6],[2,0,7,12,9,7]]

def indices4_0 : List (Nat × Nat) := [(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,45),(41,41),(42,42),(43,43),(44,44),(20,20),(20,20),(20,20),(20,20),(20,20),(20,20),(29,29),(30,30),(31,31),(32,32)]

theorem indexed4_0 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_0 indices4_0 = true := by
  decide +kernel

theorem checked4_0 : stepCheck (tableFrame 4) source4_0 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5 source4_0
    indices4_0 indexed4_0

theorem check4 : stepCheck (tableFrame 4) residual4 prefixes5 = true := by
  have hs : residual4 = source4_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked4_0

theorem step4 (Q Z : List Nat) (he : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes4 ++ residual4) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step4 Q Z he hold
    exact prefix_append_left _ residual5 Z hz
  · exact transfer (tableFrame 4) residual4 prefixes5 Q Z
      (by decide) (by decide) (by decide) check4 hnew he

def source5_0 : List (List Nat) := [[3,2,7,10,2,14],[3,2,7,10,2,15],[3,2,7,10,2,16],[3,2,7,10,2,17],[3,2,7,11,13,11],[3,2,7,11,13,12],[3,2,7,11,13,13],[3,2,7,11,13,14],[3,2,7,11,13,15],[3,2,7,11,13,16],[3,2,7,11,13,17],[3,2,7,11,13,18],[3,2,7,11,14,0],[3,2,7,11,14,1],[3,2,7,11,14,2],[3,2,7,11,14,3],[3,2,7,11,14,9]]

def indices5_0 : List (Nat × Nat) := [(58,59),(60,61),(62,63),(64,65),(66,67),(68,69),(70,71),(72,73),(74,75),(76,77),(78,79),(80,81),(82,83),(84,85),(86,87),(88,89),(90,91)]

theorem indexed5_0 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_0 indices5_0 = true := by
  decide +kernel

theorem checked5_0 : stepCheck (tableFrame 5) source5_0 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6 source5_0
    indices5_0 indexed5_0

theorem check5 : stepCheck (tableFrame 5) residual5 prefixes6 = true := by
  have hs : residual5 = source5_0 := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    checked5_0

theorem step5 (Q Z : List Nat) (he : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes5 ++ residual5) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step5 Q Z he hold
    exact prefix_append_left _ residual6 Z hz
  · exact transfer (tableFrame 5) residual5 prefixes6 Q Z
      (by decide) (by decide) (by decide) check5 hnew he

def source6_0 : List (List Nat) := [[7,4,15,0,6,8],[7,4,15,0,6,9],[7,4,15,0,6,10],[7,4,15,0,6,11],[7,4,15,0,6,12],[7,4,15,0,6,13],[7,4,15,0,6,14],[7,4,15,0,6,15],[7,4,15,3,8,3],[7,4,15,3,8,4],[7,4,15,3,8,5],[7,4,15,3,8,6],[7,4,15,3,8,7],[7,4,15,3,8,8],[7,4,15,3,8,9],[7,4,15,3,8,10],[7,4,15,3,8,11],[7,4,15,3,8,12],[7,4,15,3,8,13],[7,4,15,3,8,14],[7,4,15,3,8,15],[7,4,15,3,8,16],[7,4,15,3,8,17],[7,4,15,3,8,18]]

def indices6_0 : List (Nat × Nat) := [(52,52),(53,54),(46,46),(47,47),(48,48),(49,49),(50,50),(51,51),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,65),(56,56),(57,57),(58,58),(59,59),(60,60),(61,61),(62,62),(63,63),(64,64)]

theorem indexed6_0 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_0 indices6_0 = true := by
  decide +kernel

theorem checked6_0 : stepCheck (tableFrame 6) source6_0 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_0
    indices6_0 indexed6_0

def source6_1 : List (List Nat) := [[7,4,15,3,9,1],[7,4,15,3,9,2],[7,4,15,3,9,3],[7,4,15,3,9,4],[7,4,15,3,9,5],[7,4,15,3,9,6],[7,4,15,3,9,7],[7,4,15,3,9,8],[7,4,15,3,9,9],[7,4,15,3,10,0]]

def indices6_1 : List (Nat × Nat) := [(66,66),(67,67),(68,68),(69,69),(70,70),(71,71),(72,72),(73,73),(74,75),(55,55)]

theorem indexed6_1 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_1 indices6_1 = true := by
  decide +kernel

theorem checked6_1 : stepCheck (tableFrame 6) source6_1 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7 source6_1
    indices6_1 indexed6_1

theorem check6 : stepCheck (tableFrame 6) residual6 prefixes7 = true := by
  have hs : residual6 = source6_0 ++ (source6_1) := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro checked6_0 (checked6_1)

theorem step6 (Q Z : List Nat) (he : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes6 ++ residual6) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step6 Q Z he hold
    exact prefix_append_left _ residual7 Z hz
  · exact transfer (tableFrame 6) residual6 prefixes7 Q Z
      (by decide) (by decide) (by decide) check6 hnew he

def source7_0 : List (List Nat) := [[8,11,10,6,6,7],[8,11,10,6,6,8],[8,11,10,6,6,9],[8,11,10,6,6,10],[8,11,10,6,6,11],[8,11,10,6,6,12],[8,11,10,6,6,14],[8,11,10,6,6,15],[8,11,10,6,6,16],[8,11,10,9,4,1],[8,11,10,9,11,9],[8,11,10,9,11,10],[8,11,10,9,11,11],[8,11,10,9,11,12],[8,11,10,9,11,13],[8,11,10,9,11,14],[8,11,10,9,11,15],[8,11,10,9,11,16],[8,11,10,9,11,17],[8,11,10,9,11,18],[8,11,10,9,12,10],[8,11,10,9,12,11],[8,11,10,9,12,12],[8,11,10,9,12,13]]

def indices7_0 : List (Nat × Nat) := [(92,93),(94,95),(96,104),(97,98),(99,100),(101,102),(103,104),(105,106),(107,108),(90,91),(109,110),(111,112),(113,114),(115,116),(117,118),(119,120),(121,122),(123,124),(125,126),(127,128),(129,130),(131,132),(133,134),(135,136)]

theorem indexed7_0 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_0 indices7_0 = true := by
  decide +kernel

theorem checked7_0 : stepCheck (tableFrame 7) source7_0 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_0
    indices7_0 indexed7_0

def source7_1 : List (List Nat) := [[8,11,10,9,12,14],[8,11,10,9,12,15],[8,11,10,9,12,16],[8,11,10,9,12,17],[8,11,10,9,12,18],[8,11,10,9,13,9]]

def indices7_1 : List (Nat × Nat) := [(137,138),(139,140),(141,142),(143,144),(145,146),(147,148)]

theorem indexed7_1 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_1 indices7_1 = true := by
  decide +kernel

theorem checked7_1 : stepCheck (tableFrame 7) source7_1 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8 source7_1
    indices7_1 indexed7_1

theorem check7 : stepCheck (tableFrame 7) residual7 prefixes8 = true := by
  have hs : residual7 = source7_0 ++ (source7_1) := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro checked7_0 (checked7_1)

theorem step7 (Q Z : List Nat) (he : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes7 ++ residual7) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step7 Q Z he hold
    exact prefix_append_left _ residual8 Z hz
  · exact transfer (tableFrame 7) residual7 prefixes8 Q Z
      (by decide) (by decide) (by decide) check7 hnew he

#print axioms step7
end N228RootPrefix173FifthCuts
