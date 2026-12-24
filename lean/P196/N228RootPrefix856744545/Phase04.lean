import P196.N228RootPrefix856744545.Data
import P196.N228IndexedPrefixCertificate.Basic
import P196.N76LiteralBridge.Adapter

namespace N228RootPrefix856744545
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def source4_00 : List (List Nat) := [[2,10,6,6,4,4,16,18,17],[2,10,6,6,4,4,16,18,18],[2,10,6,6,4,5,9,1,0],[2,10,6,6,4,5,9,1,1],[2,10,6,6,4,5,17,18,18],[2,10,6,6,4,5,18,9,9]]
def indices4_00 : List (Nat × Nat) := [(0,0),(1,1),(5,5),(6,6),(2,2),(3,4)]

theorem indexed4_00 : N228IndexedPrefixCertificate.check
    (tableFrame 4) prefixes5 source4_00 indices4_00 = true := by
  decide +kernel

theorem check4_00 : stepCheck (tableFrame 4) source4_00 prefixes5 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 4) prefixes5
    source4_00 indices4_00 indexed4_00

theorem check4 : stepCheck (tableFrame 4) prefixes4 prefixes5 = true :=
  check4_00

theorem step4 (Q Z : List Nat) (hE : Accept (tableFrame 4) Q Z)
    (hp : HasPrefix prefixes4 Q) : HasPrefix prefixes5 Z :=
  transfer (tableFrame 4) prefixes4 prefixes5 Q Z
    (by decide) (by decide) (by decide) check4 hp hE

def source5_00 : List (List Nat) := [[3,3,7,12,10,8,11,16,17],[3,3,7,12,10,8,11,16,18],[3,3,7,12,10,9,13,17,18],[3,3,7,12,10,9,14,8,9],[3,3,7,12,10,9,14,9,0],[3,3,7,12,10,9,14,10,1],[3,3,7,12,10,9,14,10,2]]
def indices5_00 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(8,9),(6,7),(10,11),(12,13)]

theorem indexed5_00 : N228IndexedPrefixCertificate.check
    (tableFrame 5) prefixes6 source5_00 indices5_00 = true := by
  decide +kernel

theorem check5_00 : stepCheck (tableFrame 5) source5_00 prefixes6 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 5) prefixes6
    source5_00 indices5_00 indexed5_00

theorem check5 : stepCheck (tableFrame 5) prefixes5 prefixes6 = true :=
  check5_00

theorem step5 (Q Z : List Nat) (hE : Accept (tableFrame 5) Q Z)
    (hp : HasPrefix prefixes5 Q) : HasPrefix prefixes6 Z :=
  transfer (tableFrame 5) prefixes5 prefixes6 Q Z
    (by decide) (by decide) (by decide) check5 hp hE

def source6_00 : List (List Nat) := [[7,6,15,5,1,18,3,14,15],[7,6,15,5,1,18,3,14,16],[7,6,15,5,1,18,3,14,17],[7,6,15,5,1,18,3,14,18],[7,6,15,5,2,0,8,16,17],[7,6,15,5,2,0,8,16,18],[7,6,15,5,2,0,9,9,1],[7,6,15,5,2,0,9,9,2],[7,6,15,5,2,0,9,17,18],[7,6,15,5,2,0,9,18,9],[7,6,15,5,2,0,10,1,3],[7,6,15,5,2,0,10,1,4],[7,6,15,5,2,0,10,1,5],[7,6,15,5,2,0,10,1,6]]
def indices6_00 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(3,3),(8,8),(9,9),(10,10),(11,11),(12,12),(13,14),(4,4),(5,5),(6,6),(7,7)]

theorem indexed6_00 : N228IndexedPrefixCertificate.check
    (tableFrame 6) prefixes7 source6_00 indices6_00 = true := by
  decide +kernel

theorem check6_00 : stepCheck (tableFrame 6) source6_00 prefixes7 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 6) prefixes7
    source6_00 indices6_00 indexed6_00

theorem check6 : stepCheck (tableFrame 6) prefixes6 prefixes7 = true :=
  check6_00

theorem step6 (Q Z : List Nat) (hE : Accept (tableFrame 6) Q Z)
    (hp : HasPrefix prefixes6 Q) : HasPrefix prefixes7 Z :=
  transfer (tableFrame 6) prefixes6 prefixes7 Q Z
    (by decide) (by decide) (by decide) check6 hp hE

def source7_00 : List (List Nat) := [[8,13,12,11,6,10,12,8,11],[8,13,12,11,6,10,12,8,12],[8,13,12,11,6,10,12,8,13],[8,13,12,11,6,10,12,8,14],[8,13,12,11,7,2,1,2,4],[8,13,12,11,7,2,1,2,5],[8,13,12,11,7,2,1,2,6],[8,13,12,11,7,2,1,2,7],[8,13,12,11,7,2,8,15,15],[8,13,12,11,7,2,8,15,16],[8,13,12,11,7,2,9,18,10],[8,13,12,11,7,2,9,18,11],[8,13,12,11,7,2,10,7,17],[8,13,12,11,7,2,10,8,8],[8,13,12,11,7,2,10,8,9]]
def indices7_00 : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),(16,17),(18,19),(26,27),(28,29),(20,21),(22,23),(24,25)]

theorem indexed7_00 : N228IndexedPrefixCertificate.check
    (tableFrame 7) prefixes8 source7_00 indices7_00 = true := by
  decide +kernel

theorem check7_00 : stepCheck (tableFrame 7) source7_00 prefixes8 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 7) prefixes8
    source7_00 indices7_00 indexed7_00

theorem check7 : stepCheck (tableFrame 7) prefixes7 prefixes8 = true :=
  check7_00

theorem step7 (Q Z : List Nat) (hE : Accept (tableFrame 7) Q Z)
    (hp : HasPrefix prefixes7 Q) : HasPrefix prefixes8 Z :=
  transfer (tableFrame 7) prefixes7 prefixes8 Q Z
    (by decide) (by decide) (by decide) check7 hp hE

end N228RootPrefix856744545
