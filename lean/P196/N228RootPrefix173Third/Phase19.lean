import P196.N228RootPrefix173Third.Data

namespace N228RootPrefix173Third
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source19_0 : List (List Nat) := [[8,9],[8,10],[8,11],[8,12],[9,5],[9,6],[9,7],[9,8],[9,9],[9,10],[9,11],[9,12],[9,13],[9,14],[9,15],[10,6],[10,7],[10,8],[10,9],[10,10],[10,11],[10,12],[10,13],[10,14],[10,15],[10,16],[10,17],[11,8],[11,9],[11,17],[11,18]]

def indices19_0 : List (Nat × Nat) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(3,4),(5,6),(7,8),(9,10),(11,12),(14,15),(16,17),(18,19),(13,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(38,39),(37,40),(41,42),(43,44)]

theorem indexed19_0 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_0 indices19_0 = true := by
  decide +kernel

theorem checked19_0 : stepCheck (tableFrame 19) source19_0 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20 source19_0
    indices19_0 indexed19_0

theorem check19 : stepCheck (tableFrame 19) prefixes19 prefixes20 = true := by
  have hs : prefixes19 = source19_0 := rfl
  rw [hs]
  simpa only [stepCheck, List.all_append, Bool.and_eq_true] using
    checked19_0

theorem step19 (Q Z : List Nat) (hE : Accept (tableFrame 19) Q Z)
    (hp : HasPrefix prefixes19 Q) : HasPrefix prefixes20 Z :=
  transfer (tableFrame 19) prefixes19 prefixes20 Q Z (by decide)
    (by decide) (by decide) check19 hp hE

#print axioms step19
end N228RootPrefix173Third
