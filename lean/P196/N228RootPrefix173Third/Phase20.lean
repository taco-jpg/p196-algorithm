import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source20_0 : List (List Nat) := [[0,0],[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[0,7],[0,8],[0,9],[0,10],[0,11],[0,12],[1,9],[1,13],[1,14],[1,15],[1,16],[1,17],[1,18],[2,0],[2,1],[2,2],[2,3],[2,4],[2,5],[2,6],[2,7],[2,8],[2,9],[2,10],[2,11]]

def indices20_0 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,10),(1,1),(2,2),(3,3),(16,17),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(18,18),(19,19),(20,20),(21,21),(22,22),(23,23),(24,24),(25,25),(26,26),(27,28),(19,19),(20,20)]

theorem indexed20_0 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_0 indices20_0 = true := by
  decide +kernel

theorem checked20_0 : stepCheck (tableFrame 20) source20_0 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_0
    indices20_0 indexed20_0

def source20_1 : List (List Nat) := [[2,12],[2,13],[2,14],[2,15],[2,16],[3,9],[3,17],[3,18],[4,0],[4,15],[4,16],[4,17],[4,18]]

def indices20_1 : List (Nat × Nat) := [(21,21),(22,22),(23,23),(24,24),(25,25),(30,31),(29,29),(30,30),(32,32),(33,33),(34,34),(35,35),(36,36)]

theorem indexed20_1 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_1 indices20_1 = true := by
  decide +kernel

theorem checked20_1 : stepCheck (tableFrame 20) source20_1 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21 source20_1
    indices20_1 indexed20_1

theorem check20 : stepCheck (tableFrame 20) prefixes20 prefixes21 = true := by
  have hs : prefixes20 = source20_0 ++ source20_1 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (checked20_0) checked20_1

theorem step20 (Q Z : List Nat) (hE : Accept (tableFrame 20) Q Z)
    (hp : HasPrefix prefixes20 Q) : HasPrefix prefixes21 Z :=
  transfer (tableFrame 20) prefixes20 prefixes21 Q Z (by decide)
    (by decide) (by decide) check20 hp hE

#print axioms step20
end N228RootPrefix173Third
