import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source17_0 : List (List Nat) := [[3,0],[3,1],[3,2],[3,3],[3,4],[3,5],[3,6],[3,7],[3,8],[3,9],[3,10],[6,12],[6,13],[7,4],[7,5],[7,6],[7,7],[7,8],[7,9],[7,10],[7,11],[7,12],[7,13],[7,14],[9,10],[9,11],[9,12],[9,13],[9,14],[9,15],[10,16],[10,17]]

def indices17_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,21),(19,20),(22,23),(24,25),(26,27),(28,29),(30,31),(32,33),(34,35),(36,46),(37,38),(39,40),(41,42),(43,44),(45,46),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed17_0 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 source17_0 indices17_0 = true := by
  decide +kernel

theorem checked17_0 : stepCheck (tableFrame 17) source17_0 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18 source17_0
    indices17_0 indexed17_0

def source17_1 : List (List Nat) := [[11,8],[11,9],[11,10],[11,11],[11,12],[11,13],[11,14],[11,15],[11,16],[11,17],[11,18]]

def indices17_1 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]

theorem indexed17_1 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 source17_1 indices17_1 = true := by
  decide +kernel

theorem checked17_1 : stepCheck (tableFrame 17) source17_1 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18 source17_1
    indices17_1 indexed17_1

theorem check17 : stepCheck (tableFrame 17) prefixes17 prefixes18 = true := by
  have hs : prefixes17 = source17_0 ++ source17_1 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    And.intro (checked17_0) checked17_1

theorem step17 (Q Z : List Nat) (hE : Accept (tableFrame 17) Q Z)
    (hp : HasPrefix prefixes17 Q) : HasPrefix prefixes18 Z :=
  transfer (tableFrame 17) prefixes17 prefixes18 Q Z (by decide)
    (by decide) (by decide) check17 hp hE

#print axioms step17
end N228RootPrefix173Third
