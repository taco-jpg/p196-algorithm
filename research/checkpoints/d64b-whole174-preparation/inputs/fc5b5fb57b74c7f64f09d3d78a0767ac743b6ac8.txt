import P196.N228RootPrefix17414.Data
import P196.N228IndexedPrefixCertificate.Basic
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228RootPrefix17414
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Candidate indices come only from saved transition rows. This definition
does not assert their validity: each proposed pair is checked below by the
unchanged kernel-checked indexed certificate interface. -/
def pickIndex (f : Frame) (D : List (List Nat)) (P : List Nat) (b : Nat) :
    List Nat → Nat
  | [] => 0
  | i::I =>
      if N228IndexedPrefixCertificate.choiceCheck f D P b i = true then i
      else pickIndex f D P b I

def proposalIndices (f : Frame) (D : List (List Nat)) :
    List (List Nat) → List (List Nat) → List (Nat × Nat)
  | P::S, J::C =>
      (pickIndex f D P 0 J, pickIndex f D P 1 J) :: proposalIndices f D S C
  | _, _ => []

end N228RootPrefix17414
