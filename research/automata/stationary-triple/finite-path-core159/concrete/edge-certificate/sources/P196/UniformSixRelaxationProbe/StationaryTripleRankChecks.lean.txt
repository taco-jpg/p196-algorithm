import P196.UniformSixRelaxationProbe.StationaryTripleRankData
import P196.UniformSixRelaxationProbe.StationaryTripleRankChecksCore

/-! Concrete rank checker, using the accepted logical executable-row adapter.
The exact same literal rank 和 direction occur at both edge endpoints. -/
namespace UniformSixRelaxationProbe.StationaryTripleRankChecks
open StationaryTripleRankData StationaryGraphCertificate
set_option autoImplicit false
set_option Elab.async false

def edgeCheck (u v : Nat) : Bool :=
  StationaryTripleRankChecksCore.edgeCheck rank removedOut u v

def rowCheck (u : Nat) : Bool :=
  StationaryTripleRankChecksCore.rowCheck rank removedOut u

theorem edgeCheck_sound (u v : Fin count)
    (h : edgeCheck u.val v.val = true) :
    (0 < rank u → removedOut u = true → 0 < rank v ∧ rank v < rank u) ∧
    (0 < rank v → removedOut v = false → 0 < rank u ∧ rank u < rank v) :=
  StationaryTripleRankChecksCore.edgeCheck_sound rank removedOut u v h

theorem computed_edge_rank (u v : Fin count) (targets : List Nat)
    (hrow : computedRow u.val = some targets)
    (hmem : v.val ∈ targets) (hcheck : rowCheck u.val = true) :
    (0 < rank u → removedOut u = true → 0 < rank v ∧ rank v < rank u) ∧
    (0 < rank v → removedOut v = false → 0 < rank u ∧ rank u < rank v) :=
  StationaryTripleRankChecksCore.computed_edge_rank rank removedOut u v targets hrow hmem hcheck

#print axioms edgeCheck_sound
#print axioms computed_edge_rank
end UniformSixRelaxationProbe.StationaryTripleRankChecks
