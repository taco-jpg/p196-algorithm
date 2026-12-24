import P196.N228RootPrefix173FifthCuts.Data
import P196.N228RootPrefix173OddFourths.Phase08

namespace N228RootPrefix173FifthCuts
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source8_0 : List (List Nat) := [[3,1,9,9,2],[3,1,9,9,3],[3,1,13,12,14],[3,1,13,12,15],[3,1,13,12,16],[3,1,13,12,17],[3,1,13,12,18],[3,1,13,13,0],[3,1,13,13,1],[3,1,13,13,2],[3,1,13,13,3],[3,1,13,13,4],[3,1,13,13,5],[3,1,13,13,8],[3,1,13,13,9],[3,1,13,13,10],[3,1,13,13,11],[3,1,13,13,12],[3,1,13,13,13],[3,2,0,3,9],[3,2,0,4,0],[3,2,0,4,1],[3,2,0,4,2],[3,2,0,4,3]]

def indices8_0 : List (Nat × Nat) := [(90,90),(91,91),(77,77),(78,78),(79,79),(80,80),(81,81),(83,83),(84,84),(85,85),(86,86),(87,87),(88,88),(89,89),(82,83),(84,84),(85,85),(86,86),(87,87),(92,93),(94,94),(95,95),(96,96),(97,97)]

theorem indexed8_0 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_0 indices8_0 = true := by
  decide +kernel

theorem checked8_0 : stepCheck (tableFrame 8) source8_0 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_0
    indices8_0 indexed8_0

def source8_1 : List (List Nat) := [[3,2,0,4,4],[3,2,0,4,5],[3,2,0,4,6],[3,2,0,4,7],[3,2,0,4,8],[3,2,0,4,9],[3,2,0,4,10],[3,2,0,4,11],[3,2,0,4,12],[3,2,0,4,13],[3,2,0,4,14],[3,2,0,4,15],[3,2,0,4,16],[3,2,0,4,17],[3,2,0,4,18],[3,2,0,6,1],[3,2,0,6,2],[3,2,0,6,3],[3,2,0,6,4],[3,2,0,6,5],[3,2,0,6,6],[3,2,0,6,7],[3,2,0,6,8],[3,2,0,6,9]]

def indices8_1 : List (Nat × Nat) := [(98,98),(99,99),(100,100),(101,101),(102,102),(103,104),(95,95),(96,96),(97,97),(98,98),(99,99),(100,100),(101,101),(102,102),(103,103),(105,105),(106,106),(107,107),(108,108),(109,109),(110,110),(111,111),(112,112),(113,114)]

theorem indexed8_1 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_1 indices8_1 = true := by
  decide +kernel

theorem checked8_1 : stepCheck (tableFrame 8) source8_1 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_1
    indices8_1 indexed8_1

def source8_2 : List (List Nat) := [[3,2,0,6,10],[3,2,0,6,11],[3,2,0,6,12],[3,2,0,6,13],[3,2,0,6,14],[3,2,0,6,15],[3,2,0,6,16],[3,2,0,6,17],[3,2,0,6,18],[3,2,0,7,9],[3,2,0,8,0]]

def indices8_2 : List (Nat × Nat) := [(105,105),(106,106),(107,107),(108,108),(109,109),(110,110),(111,111),(112,112),(113,113),(115,116),(117,117)]

theorem indexed8_2 : N228IndexedPrefixCertificate.check
    (tableFrame 8) prefixes9 source8_2 indices8_2 = true := by
  decide +kernel

theorem checked8_2 : stepCheck (tableFrame 8) source8_2 prefixes9 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 8) prefixes9 source8_2
    indices8_2 indexed8_2

theorem check8 : stepCheck (tableFrame 8) residual8 prefixes9 = true := by
  have hs : residual8 = source8_0 ++ (source8_1 ++ (source8_2)) := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro checked8_0 (And.intro checked8_1 (checked8_2))

theorem step8 (Q Z : List Nat) (he : Accept (tableFrame 8) Q Z)
    (hp : HasPrefix prefixes8 Q) : HasPrefix prefixes9 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes8 ++ residual8) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step8 Q Z he hold
    exact prefix_append_left _ residual9 Z hz
  · exact transfer (tableFrame 8) residual8 prefixes9 Q Z
      (by decide) (by decide) (by decide) check8 hnew he

def source9_0 : List (List Nat) := [[11,4,5,7,8],[11,4,5,7,9],[11,4,5,7,10],[11,4,5,7,11],[11,4,5,7,12],[11,4,5,8,3],[11,4,5,8,4],[11,4,5,8,5],[11,4,5,8,6],[11,4,5,8,7],[11,4,5,8,8],[11,4,5,8,9],[11,4,5,8,12],[11,4,10,18,11],[11,4,10,18,12],[11,5,2,3,12],[11,5,2,3,13],[11,5,2,4,4],[11,5,2,4,5],[11,5,2,4,6],[11,5,2,4,7],[11,5,2,4,8],[11,5,2,4,9],[11,5,2,4,10]]

def indices9_0 : List (Nat × Nat) := [(151,152),(153,160),(154,155),(156,157),(158,159),(161,162),(163,164),(165,166),(167,168),(169,170),(171,172),(173,176),(174,175),(177,178),(179,180),(181,182),(183,184),(185,186),(187,188),(189,190),(191,192),(193,194),(195,205),(196,197)]

theorem indexed9_0 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_0 indices9_0 = true := by
  decide +kernel

theorem checked9_0 : stepCheck (tableFrame 9) source9_0 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_0
    indices9_0 indexed9_0

def source9_1 : List (List Nat) := [[11,5,2,4,11],[11,5,2,4,12],[11,5,2,4,13],[11,5,2,4,14],[11,5,2,6,7],[11,5,2,6,8],[11,5,2,6,9],[11,5,2,6,10],[11,5,2,6,11],[11,5,2,6,12],[11,5,2,6,13],[11,5,2,6,14],[11,5,2,6,15],[11,5,2,6,16],[11,5,2,7,16],[11,5,2,7,17],[11,5,2,8,8]]

def indices9_1 : List (Nat × Nat) := [(198,199),(200,201),(202,203),(204,205),(206,207),(208,209),(210,220),(211,212),(213,214),(215,216),(217,218),(219,220),(221,222),(223,224),(225,226),(227,228),(229,230)]

theorem indexed9_1 : N228IndexedPrefixCertificate.check
    (tableFrame 9) prefixes10 source9_1 indices9_1 = true := by
  decide +kernel

theorem checked9_1 : stepCheck (tableFrame 9) source9_1 prefixes10 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 9) prefixes10 source9_1
    indices9_1 indexed9_1

theorem check9 : stepCheck (tableFrame 9) residual9 prefixes10 = true := by
  have hs : residual9 = source9_0 ++ (source9_1) := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro checked9_0 (checked9_1)

theorem step9 (Q Z : List Nat) (he : Accept (tableFrame 9) Q Z)
    (hp : HasPrefix prefixes9 Q) : HasPrefix prefixes10 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes9 ++ residual9) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step9 Q Z he hold
    exact prefix_append_left _ residual10 Z hz
  · exact transfer (tableFrame 9) residual9 prefixes10 Q Z
      (by decide) (by decide) (by decide) check9 hnew he

def source10_0 : List (List Nat) := [[3,9,10,14,16],[3,9,10,14,17],[3,9,10,14,18],[3,9,10,15,0],[3,9,10,15,1],[3,9,10,15,2],[3,9,10,15,3],[3,9,10,15,4],[3,9,10,15,5],[3,9,10,15,9],[3,9,10,16,6],[3,9,10,16,7],[3,9,10,16,8],[3,9,10,16,9],[3,9,10,16,10],[3,9,10,16,11],[3,9,10,16,12],[3,9,10,16,13],[3,9,10,16,14],[3,9,10,16,15],[3,9,10,16,16],[3,9,10,16,17],[3,9,10,16,18],[3,9,10,17,4]]

def indices10_0 : List (Nat × Nat) := [(140,140),(141,141),(142,142),(144,144),(145,145),(146,146),(147,147),(148,148),(149,149),(143,144),(157,157),(158,158),(159,159),(150,151),(152,152),(153,153),(154,154),(155,155),(156,156),(157,157),(158,158),(159,159),(160,160),(123,123)]

theorem indexed10_0 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_0 indices10_0 = true := by
  decide +kernel

theorem checked10_0 : stepCheck (tableFrame 10) source10_0 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_0
    indices10_0 indexed10_0

def source10_1 : List (List Nat) := [[3,9,10,17,5],[3,9,10,17,9],[3,10,1,18,3],[3,10,1,18,4],[3,10,1,18,5],[3,10,1,18,6],[3,11,4,7,4],[3,11,4,7,5],[3,11,4,7,6],[3,11,4,7,7],[3,11,4,8,8],[3,11,4,8,9],[3,11,4,8,10],[3,11,4,8,11],[3,11,4,8,12],[3,11,4,8,13],[3,11,4,8,14],[3,11,4,8,15],[3,11,4,8,16],[3,11,4,8,17],[3,11,4,8,18],[3,11,4,9,0],[3,11,4,9,1],[3,11,4,9,2]]

def indices10_1 : List (Nat × Nat) := [(123,123),(123,123),(125,125),(126,126),(127,127),(128,128),(39,39),(39,39),(39,39),(39,39),(40,40),(40,40),(40,40),(40,40),(40,40),(40,40),(40,40),(40,40),(40,40),(40,40),(40,40),(129,129),(130,130),(131,131)]

theorem indexed10_1 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_1 indices10_1 = true := by
  decide +kernel

theorem checked10_1 : stepCheck (tableFrame 10) source10_1 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_1
    indices10_1 indexed10_1

def source10_2 : List (List Nat) := [[3,11,4,9,3],[3,11,4,9,4],[3,11,4,9,5],[3,11,4,9,6],[3,11,4,9,7],[3,11,4,9,8],[3,11,4,9,9],[3,11,4,12,14],[3,11,4,12,15],[3,11,4,12,16],[3,11,4,12,17],[3,11,4,12,18],[3,11,4,13,0],[3,11,4,13,1],[3,11,4,13,2],[3,11,4,13,3],[3,11,4,13,4],[3,11,4,13,5],[3,11,4,13,6],[3,11,4,13,7],[3,11,4,13,8],[3,11,4,13,9],[3,11,4,13,10],[3,11,4,13,11]]

def indices10_2 : List (Nat × Nat) := [(132,132),(133,133),(134,134),(135,135),(136,136),(137,137),(138,139),(35,35),(35,35),(35,35),(35,35),(35,35),(36,36),(36,36),(36,36),(36,36),(36,36),(36,36),(36,36),(36,36),(36,36),(36,36),(36,36),(36,36)]

theorem indexed10_2 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_2 indices10_2 = true := by
  decide +kernel

theorem checked10_2 : stepCheck (tableFrame 10) source10_2 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_2
    indices10_2 indexed10_2

def source10_3 : List (List Nat) := [[3,11,4,13,12],[3,11,4,13,13],[3,11,4,15,12],[3,11,4,15,13],[3,11,4,15,14],[3,11,4,15,15],[3,11,4,16,16],[3,11,4,16,17]]

def indices10_3 : List (Nat × Nat) := [(36,36),(36,36),(38,38),(38,38),(38,38),(38,38),(39,39),(39,39)]

theorem indexed10_3 : N228IndexedPrefixCertificate.check
    (tableFrame 10) prefixes11 source10_3 indices10_3 = true := by
  decide +kernel

theorem checked10_3 : stepCheck (tableFrame 10) source10_3 prefixes11 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 10) prefixes11 source10_3
    indices10_3 indexed10_3

theorem check10 : stepCheck (tableFrame 10) residual10 prefixes11 = true := by
  have hs : residual10 = source10_0 ++ (source10_1 ++ (source10_2 ++ (source10_3))) := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro checked10_0 (And.intro checked10_1 (And.intro checked10_2 (checked10_3)))

theorem step10 (Q Z : List Nat) (he : Accept (tableFrame 10) Q Z)
    (hp : HasPrefix prefixes10 Q) : HasPrefix prefixes11 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes10 ++ residual10) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step10 Q Z he hold
    exact prefix_append_left _ residual11 Z hz
  · exact transfer (tableFrame 10) residual10 prefixes11 Q Z
      (by decide) (by decide) (by decide) check10 hnew he

def source11_0 : List (List Nat) := [[9,4,2,10,12],[9,4,2,10,13],[9,4,2,10,14],[9,4,2,10,15],[9,5,6,13,9],[9,5,6,13,10],[9,5,6,13,11],[9,5,6,13,12],[9,5,6,13,13],[9,5,6,13,14],[9,5,6,13,15],[9,5,6,13,16],[9,5,6,13,17],[9,5,6,13,18],[9,5,6,14,9],[9,13,0,6,12],[9,13,0,6,13],[9,13,0,6,14],[9,13,0,7,5],[9,13,0,7,6],[9,13,0,7,7],[9,13,0,7,8],[9,13,0,7,9],[9,13,0,7,10]]

def indices11_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(165,166),(167,168),(169,170),(171,172),(173,174),(175,176),(177,178),(179,184),(180,181)]

theorem indexed11_0 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_0 indices11_0 = true := by
  decide +kernel

theorem checked11_0 : stepCheck (tableFrame 11) source11_0 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_0
    indices11_0 indexed11_0

def source11_1 : List (List Nat) := [[9,13,0,7,11],[9,13,0,8,6],[9,13,0,8,7],[9,13,0,8,8],[9,13,0,8,9],[9,13,0,8,10],[9,13,0,8,11],[9,13,0,8,12],[9,13,0,8,13],[9,13,0,8,14],[9,13,0,8,15],[9,13,0,8,16]]

def indices11_1 : List (Nat × Nat) := [(182,183),(185,186),(187,188),(189,190),(191,201),(192,193),(194,195),(196,197),(198,199),(200,201),(202,203),(204,205)]

theorem indexed11_1 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_1 indices11_1 = true := by
  decide +kernel

theorem checked11_1 : stepCheck (tableFrame 11) source11_1 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_1
    indices11_1 indexed11_1

theorem check11 : stepCheck (tableFrame 11) residual11 prefixes12 = true := by
  have hs : residual11 = source11_0 ++ (source11_1) := rfl
  rw [hs]
  simpa only [stepCheck,List.all_append,Bool.and_eq_true] using
    And.intro checked11_0 (checked11_1)

theorem step11 (Q Z : List Nat) (he : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z := by
  change HasPrefix (N228RootPrefix173OddFourths.prefixes11 ++ residual11) Q at hp
  rcases prefix_append_cases _ _ _ hp with hold | hnew
  · have hz := N228RootPrefix173OddFourths.step11 Q Z he hold
    exact prefix_append_left _ residual12 Z hz
  · exact transfer (tableFrame 11) residual11 prefixes12 Q Z
      (by decide) (by decide) (by decide) check11 hnew he

#print axioms step11
end N228RootPrefix173FifthCuts
