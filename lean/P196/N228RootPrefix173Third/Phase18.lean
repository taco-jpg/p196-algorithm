import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source18_0 : List (List Nat) := [[7,0],[7,1],[7,2],[7,3],[7,4],[7,5],[7,6],[7,7],[7,8],[7,9],[7,10],[7,11],[7,12],[7,13],[7,14],[7,15],[7,16],[7,17],[7,18],[8,0],[8,1],[8,9],[14,4],[14,5],[14,6],[14,7],[15,8],[15,9],[15,10],[15,11],[15,12],[15,13]]

def indices18_0 : List (Nat × Nat) := [(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,26),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(27,27),(28,28),(29,30),(0,0),(1,1),(2,2),(3,3),(13,13),(4,5),(6,6),(7,7),(8,8),(9,9)]

theorem indexed18_0 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_0 indices18_0 = true := by
  decide +kernel

theorem checked18_0 : stepCheck (tableFrame 18) source18_0 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_0
    indices18_0 indexed18_0

def source18_1 : List (List Nat) := [[15,14],[15,15],[15,16],[15,17],[15,18],[16,0],[16,1],[16,2],[16,3],[16,4],[16,5],[16,6],[16,7],[16,8],[16,9]]

def indices18_1 : List (Nat × Nat) := [(10,10),(11,11),(12,12),(13,13),(14,14),(16,16),(17,17),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(15,16)]

theorem indexed18_1 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_1 indices18_1 = true := by
  decide +kernel

theorem checked18_1 : stepCheck (tableFrame 18) source18_1 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19 source18_1
    indices18_1 indexed18_1

theorem check18 : stepCheck (tableFrame 18) prefixes18 prefixes19 = true := by
  have hs : prefixes18 = source18_0 ++ source18_1 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (checked18_0) checked18_1

theorem step18 (Q Z : List Nat) (hE : Accept (tableFrame 18) Q Z)
    (hp : HasPrefix prefixes18 Q) : HasPrefix prefixes19 Z :=
  transfer (tableFrame 18) prefixes18 prefixes19 Q Z (by decide)
    (by decide) (by decide) check18 hp hE

#print axioms step18
end N228RootPrefix173Third
