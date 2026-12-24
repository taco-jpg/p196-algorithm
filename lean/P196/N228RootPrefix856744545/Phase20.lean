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

def source20_00 : List (List Nat) := [[0,10]]
def indices20_00 : List (Nat × Nat) := [(0,0)]

theorem indexed20_00 : N228IndexedPrefixCertificate.check
    (tableFrame 20) prefixes21 source20_00 indices20_00 = true := by
  decide +kernel

theorem check20_00 : stepCheck (tableFrame 20) source20_00 prefixes21 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 20) prefixes21
    source20_00 indices20_00 indexed20_00

theorem check20 : stepCheck (tableFrame 20) prefixes20 prefixes21 = true :=
  check20_00

theorem step20 (Q Z : List Nat) (hE : Accept (tableFrame 20) Q Z)
    (hp : HasPrefix prefixes20 Q) : HasPrefix prefixes21 Z :=
  transfer (tableFrame 20) prefixes20 prefixes21 Q Z
    (by decide) (by decide) (by decide) check20 hp hE

def source21_00 : List (List Nat) := [[0,1]]
def indices21_00 : List (Nat × Nat) := [(0,0)]

theorem indexed21_00 : N228IndexedPrefixCertificate.check
    (tableFrame 21) prefixes22 source21_00 indices21_00 = true := by
  decide +kernel

theorem check21_00 : stepCheck (tableFrame 21) source21_00 prefixes22 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 21) prefixes22
    source21_00 indices21_00 indexed21_00

theorem check21 : stepCheck (tableFrame 21) prefixes21 prefixes22 = true :=
  check21_00

theorem step21 (Q Z : List Nat) (hE : Accept (tableFrame 21) Q Z)
    (hp : HasPrefix prefixes21 Q) : HasPrefix prefixes22 Z :=
  transfer (tableFrame 21) prefixes21 prefixes22 Q Z
    (by decide) (by decide) (by decide) check21 hp hE

def source22_00 : List (List Nat) := [[0]]
def indices22_00 : List (Nat × Nat) := [(0,0)]

theorem indexed22_00 : N228IndexedPrefixCertificate.check
    (tableFrame 22) prefixes23 source22_00 indices22_00 = true := by
  decide +kernel

theorem check22_00 : stepCheck (tableFrame 22) source22_00 prefixes23 = true :=
  N228IndexedPrefixCertificate.sound (tableFrame 22) prefixes23
    source22_00 indices22_00 indexed22_00

theorem check22 : stepCheck (tableFrame 22) prefixes22 prefixes23 = true :=
  check22_00

theorem step22 (Q Z : List Nat) (hE : Accept (tableFrame 22) Q Z)
    (hp : HasPrefix prefixes22 Q) : HasPrefix prefixes23 Z :=
  transfer (tableFrame 22) prefixes22 prefixes23 Q Z
    (by decide) (by decide) (by decide) check22 hp hE

end N228RootPrefix856744545
