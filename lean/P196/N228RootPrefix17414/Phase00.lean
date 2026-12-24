import P196.N228RootPrefix17414.Support

namespace N228RootPrefix17414
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def source0_0 : List (List Nat) := [[17,4,14,0],[17,4,14,1],[17,4,14,2],[17,4,14,3],[17,4,14,4],[17,4,14,5],[17,4,14,6],[17,4,14,7],[17,4,14,8],[17,4,14,9],[17,4,14,10],[17,4,14,11],[17,4,14,12],[17,4,14,13],[17,4,14,14],[17,4,14,15],[17,4,14,16],[17,4,14,17],[17,4,14,18]]

private def indices0_0 : List (Nat × Nat) := [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(0,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(10,10)]

private theorem indexed0_0 :
    N228IndexedPrefixCertificate.check (tableFrame 0) prefixes1
      source0_0 indices0_0 = true := by
  decide +kernel

private theorem piece0_0 :
    stepCheck (tableFrame 0) source0_0 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0)
    prefixes1 source0_0 indices0_0 indexed0_0

theorem checked0 : stepCheck (tableFrame 0) prefixes0 prefixes1 = true := by
  exact piece0_0

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  transfer (tableFrame 0) prefixes0 prefixes1 Q Z
    (by decide) (by decide) (by decide) checked0 hp hE

private def source1_0 : List (List Nat) := [[12,12,9,4],[12,12,9,5],[12,12,9,6],[12,12,9,7],[12,12,9,8],[12,12,9,9],[12,12,9,10],[12,12,9,11],[12,12,9,12],[12,12,9,13],[12,12,9,14]]

private def indices1_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(0,10),(11,12),(13,14),(15,16),(17,18),(19,20)]

private theorem indexed1_0 :
    N228IndexedPrefixCertificate.check (tableFrame 1) prefixes2
      source1_0 indices1_0 = true := by
  decide +kernel

private theorem piece1_0 :
    stepCheck (tableFrame 1) source1_0 prefixes2 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 1)
    prefixes2 source1_0 indices1_0 indexed1_0

theorem checked1 : stepCheck (tableFrame 1) prefixes1 prefixes2 = true := by
  exact piece1_0

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  transfer (tableFrame 1) prefixes1 prefixes2 Q Z
    (by decide) (by decide) (by decide) checked1 hp hE

private def source2_0 : List (List Nat) := [[6,5,9,9],[6,5,9,10],[6,5,9,11],[6,5,9,12],[6,5,9,13],[6,5,9,14],[6,5,9,15],[6,5,9,16],[6,5,9,17],[6,5,9,18],[6,6,0,0],[6,6,0,1],[6,6,0,2],[6,6,0,3],[6,6,0,4],[6,6,0,5],[6,6,0,6],[6,6,0,7],[6,6,0,8],[6,6,0,9],[6,6,0,10]]

private def indices2_0 : List (Nat × Nat) := [(0,10),(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),(9,9),(11,11),(12,12),(13,13),(14,14),(15,15),(16,16),(17,17),(18,18),(19,19),(20,21),(12,12)]

private theorem indexed2_0 :
    N228IndexedPrefixCertificate.check (tableFrame 2) prefixes3
      source2_0 indices2_0 = true := by
  decide +kernel

private theorem piece2_0 :
    stepCheck (tableFrame 2) source2_0 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2)
    prefixes3 source2_0 indices2_0 indexed2_0

theorem checked2 : stepCheck (tableFrame 2) prefixes2 prefixes3 = true := by
  exact piece2_0

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  transfer (tableFrame 2) prefixes2 prefixes3 Q Z
    (by decide) (by decide) (by decide) checked2 hp hE

private def source3_0 : List (List Nat) := [[10,11,14,18],[10,11,15,0],[10,11,15,1],[10,11,15,2],[10,11,15,3],[10,11,15,4],[10,11,15,5],[10,11,15,6],[10,11,15,7],[10,11,15,8],[10,11,15,9],[10,12,6,0],[10,12,6,1],[10,12,6,2],[10,12,6,3],[10,12,6,4],[10,12,6,5],[10,12,6,6],[10,12,6,7],[10,12,6,8],[10,12,6,9],[10,12,6,10]]

private def indices3_0 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(10,20),(21,22),(23,24),(25,26),(27,28),(29,30),(31,32),(33,34),(35,36),(37,38),(39,42),(40,41)]

private theorem indexed3_0 :
    N228IndexedPrefixCertificate.check (tableFrame 3) prefixes4
      source3_0 indices3_0 = true := by
  decide +kernel

private theorem piece3_0 :
    stepCheck (tableFrame 3) source3_0 prefixes4 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 3)
    prefixes4 source3_0 indices3_0 indexed3_0

theorem checked3 : stepCheck (tableFrame 3) prefixes3 prefixes4 = true := by
  exact piece3_0

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  transfer (tableFrame 3) prefixes3 prefixes4 Q Z
    (by decide) (by decide) (by decide) checked3 hp hE

#print axioms checked0
#print axioms checked1
#print axioms checked2
#print axioms checked3
end N228RootPrefix17414
