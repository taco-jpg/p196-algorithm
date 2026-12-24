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

def source16_00 : List (List Nat) := [[4,0,1,16],[4,0,2,3],[4,0,2,4],[4,0,2,6],[4,0,2,14]]
def indices16_00 : List (Nat × Nat) := [(0,0),(1,1),(2,2),(4,4),(3,3)]

theorem indexed16_00 : N228IndexedPrefixCertificate.check
    (tableFrame 16) prefixes17 source16_00 indices16_00 = true := by
  decide +kernel

theorem check16_00 : stepCheck (tableFrame 16) source16_00 prefixes17 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 16) prefixes17
    source16_00 indices16_00 indexed16_00

theorem check16 : stepCheck (tableFrame 16) prefixes16 prefixes17 = true :=
  check16_00

theorem step16 (Q Z : List Nat) (hE : Accept (tableFrame 16) Q Z)
    (hp : HasPrefix prefixes16 Q) : HasPrefix prefixes17 Z :=
  transfer (tableFrame 16) prefixes16 prefixes17 Q Z
    (by decide) (by decide) (by decide) check16 hp hE

def source17_00 : List (List Nat) := [[7,4,1,8],[7,4,2,5],[7,4,2,6],[7,4,2,7],[7,4,2,8]]
def indices17_00 : List (Nat × Nat) := [(0,0),(1,1),(1,1),(1,1),(1,1)]

theorem indexed17_00 : N228IndexedPrefixCertificate.check
    (tableFrame 17) prefixes18 source17_00 indices17_00 = true := by
  decide +kernel

theorem check17_00 : stepCheck (tableFrame 17) source17_00 prefixes18 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 17) prefixes18
    source17_00 indices17_00 indexed17_00

theorem check17 : stepCheck (tableFrame 17) prefixes17 prefixes18 = true :=
  check17_00

theorem step17 (Q Z : List Nat) (hE : Accept (tableFrame 17) Q Z)
    (hp : HasPrefix prefixes17 Q) : HasPrefix prefixes18 Z :=
  transfer (tableFrame 17) prefixes17 prefixes18 Q Z
    (by decide) (by decide) (by decide) check17 hp hE

def source18_00 : List (List Nat) := [[15,8,2],[15,8,4]]
def indices18_00 : List (Nat × Nat) := [(0,0),(1,1)]

theorem indexed18_00 : N228IndexedPrefixCertificate.check
    (tableFrame 18) prefixes19 source18_00 indices18_00 = true := by
  decide +kernel

theorem check18_00 : stepCheck (tableFrame 18) source18_00 prefixes19 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 18) prefixes19
    source18_00 indices18_00 indexed18_00

theorem check18 : stepCheck (tableFrame 18) prefixes18 prefixes19 = true :=
  check18_00

theorem step18 (Q Z : List Nat) (hE : Accept (tableFrame 18) Q Z)
    (hp : HasPrefix prefixes18 Q) : HasPrefix prefixes19 Z :=
  transfer (tableFrame 18) prefixes18 prefixes19 Q Z
    (by decide) (by decide) (by decide) check18 hp hE

def source19_00 : List (List Nat) := [[9,14,10],[9,14,12]]
def indices19_00 : List (Nat × Nat) := [(0,0),(0,0)]

theorem indexed19_00 : N228IndexedPrefixCertificate.check
    (tableFrame 19) prefixes20 source19_00 indices19_00 = true := by
  decide +kernel

theorem check19_00 : stepCheck (tableFrame 19) source19_00 prefixes20 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 19) prefixes20
    source19_00 indices19_00 indexed19_00

theorem check19 : stepCheck (tableFrame 19) prefixes19 prefixes20 = true :=
  check19_00

theorem step19 (Q Z : List Nat) (hE : Accept (tableFrame 19) Q Z)
    (hp : HasPrefix prefixes19 Q) : HasPrefix prefixes20 Z :=
  transfer (tableFrame 19) prefixes19 prefixes20 Q Z
    (by decide) (by decide) (by decide) check19 hp hE

end N228RootPrefix856744545
