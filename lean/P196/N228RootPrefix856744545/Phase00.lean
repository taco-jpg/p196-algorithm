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

def source0_00 : List (List Nat) := [[8,5,6,7,4,4,5,4,5]]
def indices0_00 : List (Nat × Nat) := [(0,0)]

theorem indexed0_00 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 source0_00 indices0_00 = true := by
  decide +kernel

theorem check0_00 : stepCheck (tableFrame 0) source0_00 prefixes1 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 0) prefixes1
    source0_00 indices0_00 indexed0_00

theorem check0 : stepCheck (tableFrame 0) prefixes0 prefixes1 = true :=
  check0_00

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  transfer (tableFrame 0) prefixes0 prefixes1 Q Z
    (by decide) (by decide) (by decide) check0 hp hE

def source1_00 : List (List Nat) := [[12,13,11,13,11,8,9,9,9]]
def indices1_00 : List (Nat × Nat) := [(0,1)]

theorem indexed1_00 : N228IndexedPrefixCertificate.check
    (tableFrame 1) prefixes2 source1_00 indices1_00 = true := by
  decide +kernel

theorem check1_00 : stepCheck (tableFrame 1) source1_00 prefixes2 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 1) prefixes2
    source1_00 indices1_00 indexed1_00

theorem check1 : stepCheck (tableFrame 1) prefixes1 prefixes2 = true :=
  check1_00

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  transfer (tableFrame 1) prefixes1 prefixes2 Q Z
    (by decide) (by decide) (by decide) check1 hp hE

def source2_00 : List (List Nat) := [[6,8,4,8,3,17,18,18,18],[6,8,4,8,3,18,9,9,9]]
def indices2_00 : List (Nat × Nat) := [(0,0),(1,2)]

theorem indexed2_00 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 source2_00 indices2_00 = true := by
  decide +kernel

theorem check2_00 : stepCheck (tableFrame 2) source2_00 prefixes3 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 2) prefixes3
    source2_00 indices2_00 indexed2_00

theorem check2 : stepCheck (tableFrame 2) prefixes2 prefixes3 = true :=
  check2_00

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  transfer (tableFrame 2) prefixes2 prefixes3 Q Z
    (by decide) (by decide) (by decide) check2 hp hE

def source3_00 : List (List Nat) := [[10,14,12,12,11,11,17,18,18],[10,14,12,12,11,12,8,9,9],[10,14,12,12,11,12,9,0,0]]
def indices3_00 : List (Nat × Nat) := [(0,1),(4,5),(2,3)]

theorem indexed3_00 : N228IndexedPrefixCertificate.check
    (tableFrame 3) prefixes4 source3_00 indices3_00 = true := by
  decide +kernel

theorem check3_00 : stepCheck (tableFrame 3) source3_00 prefixes4 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 3) prefixes4
    source3_00 indices3_00 indexed3_00

theorem check3 : stepCheck (tableFrame 3) prefixes3 prefixes4 = true :=
  check3_00

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  transfer (tableFrame 3) prefixes3 prefixes4 Q Z
    (by decide) (by decide) (by decide) check3 hp hE

end N228RootPrefix856744545
