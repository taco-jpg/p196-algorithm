import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_5_9.Data
import P196.ThreeLapSeamCycles.IndexedPrefixCertificate.Basic
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N228RootPrefix1741359
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def indices0 : List (Nat × Nat) := [(0,1)]

theorem indexed0 : N228IndexedPrefixCertificate.check
    (tableFrame 0) prefixes1 prefixes0 indices0 = true := by
  decide +kernel

theorem step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix prefixes0 Q) : HasPrefix prefixes1 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 0)
    prefixes0 prefixes1 indices0 Q Z
    (by decide) (by decide) (by decide) indexed0 hp hE

def indices1 : List (Nat × Nat) := [(0,1),(2,3)]

theorem indexed1 : N228IndexedPrefixCertificate.check
    (tableFrame 1) prefixes2 prefixes1 indices1 = true := by
  decide +kernel

theorem step1 (Q Z : List Nat) (hE : Accept (tableFrame 1) Q Z)
    (hp : HasPrefix prefixes1 Q) : HasPrefix prefixes2 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 1)
    prefixes1 prefixes2 indices1 Q Z
    (by decide) (by decide) (by decide) indexed1 hp hE

def indices2 : List (Nat × Nat) := [(1,1),(0,2),(3,3),(4,4)]

theorem indexed2 : N228IndexedPrefixCertificate.check
    (tableFrame 2) prefixes3 prefixes2 indices2 = true := by
  decide +kernel

theorem step2 (Q Z : List Nat) (hE : Accept (tableFrame 2) Q Z)
    (hp : HasPrefix prefixes2 Q) : HasPrefix prefixes3 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 2)
    prefixes2 prefixes3 indices2 Q Z
    (by decide) (by decide) (by decide) indexed2 hp hE

def indices3 : List (Nat × Nat) := [(6,7),(8,9),(0,1),(2,3),(4,5)]

theorem indexed3 : N228IndexedPrefixCertificate.check
    (tableFrame 3) prefixes4 prefixes3 indices3 = true := by
  decide +kernel

theorem step3 (Q Z : List Nat) (hE : Accept (tableFrame 3) Q Z)
    (hp : HasPrefix prefixes3 Q) : HasPrefix prefixes4 Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame 3)
    prefixes3 prefixes4 indices3 Q Z
    (by decide) (by decide) (by decide) indexed3 hp hE

#print axioms step3
end N228RootPrefix1741359
