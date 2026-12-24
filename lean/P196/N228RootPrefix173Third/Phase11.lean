import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source11_0 : List (List Nat) := [[7,0,9],[7,1,0],[7,1,6],[7,1,7],[7,1,8],[7,1,9],[7,2,0],[7,2,1],[7,2,2],[7,2,3],[7,2,4],[7,2,5],[7,2,6],[7,2,7],[7,2,8],[7,2,9],[7,3,1],[7,3,2],[7,3,3],[7,3,4],[7,3,5],[7,3,6],[7,3,7],[7,3,8],[7,3,9],[7,3,10],[7,3,11],[7,4,2],[7,4,3],[7,4,4],[7,4,5],[7,4,6]]

def indices11_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_0 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_0 indices11_0 = true := by
  decide +kernel

theorem checked11_0 : stepCheck (tableFrame 11) source11_0 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_0
    indices11_0 indexed11_0

def source11_1 : List (List Nat) := [[7,4,7],[7,4,8],[7,4,9],[7,4,10],[7,4,11],[7,4,12],[7,5,3],[7,5,4],[7,5,5],[7,5,6],[7,5,7],[7,5,8],[7,5,9],[7,5,10],[7,5,11],[7,5,12],[7,5,13],[7,5,14],[7,6,4],[7,6,5],[7,6,6],[7,6,7],[7,6,8],[7,6,9],[7,6,10],[7,6,11],[7,6,12],[7,6,13],[7,6,14],[7,6,15],[7,7,5],[7,7,6]]

def indices11_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_1 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_1 indices11_1 = true := by
  decide +kernel

theorem checked11_1 : stepCheck (tableFrame 11) source11_1 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_1
    indices11_1 indexed11_1

def source11_2 : List (List Nat) := [[7,7,7],[7,7,8],[7,7,9],[7,7,10],[7,7,11],[7,7,12],[7,7,13],[7,7,14],[7,7,15],[7,7,16],[7,8,6],[7,8,7],[7,8,8],[7,8,9],[7,8,10],[7,8,11],[7,8,12],[7,8,13],[7,8,14],[7,8,15],[7,8,16],[7,8,17],[7,9,8],[7,9,9],[7,9,10],[7,9,11],[7,9,12],[7,9,13],[7,9,14],[7,9,15],[7,9,16],[7,9,17]]

def indices11_2 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_2 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_2 indices11_2 = true := by
  decide +kernel

theorem checked11_2 : stepCheck (tableFrame 11) source11_2 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_2
    indices11_2 indexed11_2

def source11_3 : List (List Nat) := [[7,9,18],[7,10,8],[7,10,9],[7,10,10],[7,10,11],[7,10,12],[7,10,13],[7,10,14],[7,10,15],[7,10,16],[7,10,17],[7,10,18],[7,11,0],[7,11,1],[7,11,2],[7,11,3],[7,11,4],[7,11,5],[7,11,6],[7,11,7],[7,11,8],[7,11,9],[8,1,15],[8,1,16],[8,2,0],[8,2,1],[8,2,2],[8,2,3],[8,2,4],[8,2,5],[8,2,6],[8,2,7]]

def indices11_3 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_3 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_3 indices11_3 = true := by
  decide +kernel

theorem checked11_3 : stepCheck (tableFrame 11) source11_3 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_3
    indices11_3 indexed11_3

def source11_4 : List (List Nat) := [[8,2,8],[8,2,9],[8,2,10],[8,3,7],[8,3,8],[8,3,9],[8,3,10],[8,3,11],[8,4,2],[8,4,3],[8,4,4],[8,4,5],[8,4,6],[8,4,7],[8,4,8],[8,4,9],[8,4,10],[8,4,11],[8,4,12],[8,5,11],[8,5,12],[8,5,13],[8,6,4],[8,6,5],[8,6,6],[8,6,7],[8,6,8],[8,6,9],[8,6,10],[8,6,11],[8,6,12],[8,6,13]]

def indices11_4 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_4 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_4 indices11_4 = true := by
  decide +kernel

theorem checked11_4 : stepCheck (tableFrame 11) source11_4 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_4
    indices11_4 indexed11_4

def source11_5 : List (List Nat) := [[8,6,14],[8,7,6],[8,7,7],[8,7,8],[8,7,9],[8,7,10],[8,7,11],[8,7,12],[8,7,13],[8,7,14],[8,7,15],[8,8,5],[8,8,6],[8,8,7],[8,8,8],[8,8,9],[8,8,10],[8,8,11],[8,8,12],[8,8,13],[8,8,14],[8,10,7],[8,10,8],[8,10,9],[8,10,10],[8,10,11],[8,10,12],[8,10,13],[8,10,14],[8,10,15],[8,10,16],[8,10,17]]

def indices11_5 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_5 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_5 indices11_5 = true := by
  decide +kernel

theorem checked11_5 : stepCheck (tableFrame 11) source11_5 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_5
    indices11_5 indexed11_5

def source11_6 : List (List Nat) := [[8,11,8],[8,11,9],[8,11,10],[8,11,11],[8,11,12],[9,4,1],[9,4,2],[9,4,3],[9,4,4],[9,4,5],[9,4,6],[9,4,7],[9,4,8],[9,4,9],[9,4,10],[9,4,11],[9,5,1],[9,5,2],[9,5,3],[9,5,4],[9,5,5],[9,5,6],[9,5,7],[9,5,8],[9,5,9],[9,5,10],[9,5,11],[9,6,2],[9,6,3],[9,6,4],[9,6,5],[9,6,6]]

def indices11_6 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed11_6 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_6 indices11_6 = true := by
  decide +kernel

theorem checked11_6 : stepCheck (tableFrame 11) source11_6 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_6
    indices11_6 indexed11_6

def source11_7 : List (List Nat) := [[9,6,7],[9,6,8],[9,6,9],[9,6,10],[9,6,11],[9,6,12],[9,8,13],[9,8,14],[9,9,5],[9,9,6],[9,9,7],[9,9,8],[9,9,9],[9,9,10],[9,9,11],[9,9,12],[9,9,13],[9,9,14],[9,9,15],[9,9,16],[9,10,6],[9,10,7],[9,10,8],[9,10,9],[9,10,10],[9,10,11],[9,10,12],[9,10,13],[9,10,14],[9,10,15],[9,10,16],[9,11,8]]

def indices11_7 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(13,14),(16,17),(18,19),(20,21),(15,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(38,39)]

theorem indexed11_7 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_7 indices11_7 = true := by
  decide +kernel

theorem checked11_7 : stepCheck (tableFrame 11) source11_7 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_7
    indices11_7 indexed11_7

def source11_8 : List (List Nat) := [[9,11,9],[9,11,17],[9,11,18],[10,6,6],[10,6,7],[10,6,8],[10,6,9],[10,7,11],[10,7,12],[10,7,13],[10,8,4],[10,8,5],[10,8,6],[10,8,7],[10,8,8],[10,8,9],[10,8,10],[10,8,11],[10,8,12],[10,8,13],[10,8,14],[11,6,0],[11,6,1],[11,6,2],[11,6,3],[11,6,4],[11,6,8],[11,6,9],[11,7,6],[11,7,7],[11,7,8],[11,7,9]]

def indices11_8 : List (Nat × Nat) := [(37,40),(41,42),(43,44),(45,46),(47,48),(49,50),(51,52),(53,54),(55,56),(57,58),(59,60),(61,62),(63,64),(65,66),(67,68),(69,79),(70,71),(72,73),(74,75),(76,77),(78,79),(84,85),(86,87),(88,89),(90,91),(92,93),(94,95),(96,97),(98,99),(100,101),(102,103),(104,109)]

theorem indexed11_8 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_8 indices11_8 = true := by
  decide +kernel

theorem checked11_8 : stepCheck (tableFrame 11) source11_8 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_8
    indices11_8 indexed11_8

def source11_9 : List (List Nat) := [[11,7,10],[11,7,11],[11,9,3],[11,9,4],[11,9,10],[11,9,11],[11,9,12],[11,9,13],[11,10,4],[11,10,5],[11,10,6],[11,10,7],[11,10,8],[11,10,9],[11,10,10],[11,10,11],[11,10,12],[11,10,13],[11,11,5],[11,11,6],[11,11,14],[11,11,15],[11,12,7],[11,12,8],[11,12,9],[11,12,10],[11,12,11],[11,12,12],[11,12,13],[11,12,14],[11,12,15],[11,12,16]]

def indices11_9 : List (Nat × Nat) := [(105,106),(107,108),(80,81),(82,83),(110,111),(112,113),(114,115),(116,117),(118,119),(120,121),(122,123),(124,125),(126,127),(118,128),(129,130),(131,132),(133,134),(135,136),(137,138),(139,140),(141,142),(143,144),(146,147),(148,149),(145,150),(151,152),(153,154),(155,156),(157,158),(159,160),(161,162),(163,164)]

theorem indexed11_9 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_9 indices11_9 = true := by
  decide +kernel

theorem checked11_9 : stepCheck (tableFrame 11) source11_9 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_9
    indices11_9 indexed11_9

def source11_10 : List (List Nat) := [[11,13,7],[11,13,8],[11,13,9],[11,13,10],[11,13,11],[11,13,12],[11,13,13],[11,13,14],[11,13,15],[11,13,16],[11,13,17],[11,14,9]]

def indices11_10 : List (Nat × Nat) := [(166,167),(168,169),(165,170),(171,172),(173,174),(175,176),(177,178),(179,180),(181,182),(183,184),(185,186),(187,188)]

theorem indexed11_10 : N228IndexedPrefixCertificate.check
    (tableFrame 11) prefixes12 source11_10 indices11_10 = true := by
  decide +kernel

theorem checked11_10 : stepCheck (tableFrame 11) source11_10 prefixes12 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 11) prefixes12 source11_10
    indices11_10 indexed11_10

theorem check11 : stepCheck (tableFrame 11) prefixes11 prefixes12 = true := by
  have hs : prefixes11 = source11_0 ++ source11_1 ++ source11_2 ++ source11_3 ++ source11_4 ++ source11_5 ++ source11_6 ++ source11_7 ++ source11_8 ++ source11_9 ++ source11_10 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (checked11_0) checked11_1) checked11_2) checked11_3) checked11_4) checked11_5) checked11_6) checked11_7) checked11_8) checked11_9) checked11_10

theorem step11 (Q Z : List Nat) (hE : Accept (tableFrame 11) Q Z)
    (hp : HasPrefix prefixes11 Q) : HasPrefix prefixes12 Z :=
  transfer (tableFrame 11) prefixes11 prefixes12 Q Z (by decide)
    (by decide) (by decide) check11 hp hE

#print axioms step11
end N228RootPrefix173Third
