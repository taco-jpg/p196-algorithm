import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source16_0 : List (List Nat) := [[0,0],[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[0,11],[0,12],[3,9],[4,0],[4,1],[4,2],[4,3],[4,4],[4,5],[4,6],[4,7],[4,8],[4,9],[4,10],[4,11],[4,12],[4,13],[4,14],[6,13],[6,14],[6,15]]

def indices16_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(1,1),(2,2),(3,3),(11,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,23),(14,14),(15,15),(16,16),(17,17),(18,18),(24,24),(25,25),(26,26)]

theorem indexed16_0 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_0 indices16_0 = true := by
  decide +kernel

theorem checked16_0 : stepCheck (tableFrame 16) source16_0 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 source16_0
    indices16_0 indexed16_0

def source16_1 : List (List Nat) := [[6,16],[6,17],[6,18],[7,9],[8,0],[8,1],[8,2],[8,3],[8,4],[8,5],[8,6],[8,7],[8,8],[8,9],[8,10],[8,11],[8,12],[8,13],[8,14]]

def indices16_1 : List (Nat × Nat) := [(27,27),(28,28),(29,29),(30,31),(32,32),(33,33),(34,34),(35,35),(36,36),(37,37),(38,38),(39,39),(40,40),(41,42),(33,33),(34,34),(35,35),(36,36),(37,37)]

theorem indexed16_1 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_1 indices16_1 = true := by
  decide +kernel

theorem checked16_1 : stepCheck (tableFrame 16) source16_1 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17 source16_1
    indices16_1 indexed16_1

theorem check16 : stepCheck (tableFrame 16) prefixes16 prefixes17 = true := by
  have hs : prefixes16 = source16_0 ++ source16_1 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (checked16_0) checked16_1

theorem step16 (Q Z : List Nat) (hE : Accept (tableFrame 16) Q Z)
    (hp : HasPrefix prefixes16 Q) : HasPrefix prefixes17 Z :=
  transfer (tableFrame 16) prefixes16 prefixes17 Q Z (by decide)
    (by decide) (by decide) check16 hp hE

#print axioms step16
end N228RootPrefix173Third
