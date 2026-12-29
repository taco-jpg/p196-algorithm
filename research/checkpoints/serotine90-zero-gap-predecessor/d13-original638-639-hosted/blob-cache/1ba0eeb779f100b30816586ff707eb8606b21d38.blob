import P196.FiniteRankCertificate
import P196.UniformSixRelaxationProbe.StationaryGraphSemantics

/-! Logical rank checking for the original executable stationary rows.
The rank 和 direction remain parameters until concrete literal checks. -/
namespace UniformSixRelaxationProbe.StationaryTripleRankChecksCore
open StationaryGraphCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def edgeCheck (rank : Fin 82308 → Nat) (out : Fin 82308 → Bool)
    (u v : Nat) : Bool :=
  if hu : u < 82308 then
    if hv : v < 82308 then
      P196.FiniteRankCertificate.edgeCheck rank out ⟨u,hu⟩ ⟨v,hv⟩
    else false
  else false

def rowCheck (rank : Fin 82308 → Nat) (out : Fin 82308 → Bool)
    (u : Nat) : Bool :=
  match computedRow u with
  | none => true
  | some targets => targets.all (edgeCheck rank out u)

theorem edgeCheck_sound (rank : Fin 82308 → Nat) (out : Fin 82308 → Bool)
    (u v : Fin 82308) (h : edgeCheck rank out u.val v.val = true) :
    (0 < rank u → out u = true → 0 < rank v ∧ rank v < rank u) ∧
    (0 < rank v → out v = false → 0 < rank u ∧ rank u < rank v) := by
  simpa only [edgeCheck,dif_pos u.isLt,dif_pos v.isLt,
    P196.FiniteRankCertificate.edgeCheck,decide_eq_true_eq] using h

theorem computed_edge_rank (rank : Fin 82308 → Nat) (out : Fin 82308 → Bool)
    (u v : Fin 82308) (targets : List Nat)
    (hrow : computedRow u.val = some targets) (hmem : v.val ∈ targets)
    (hcheck : rowCheck rank out u.val = true) :
    (0 < rank u → out u = true → 0 < rank v ∧ rank v < rank u) ∧
    (0 < rank v → out v = false → 0 < rank u ∧ rank u < rank v) := by
  unfold rowCheck at hcheck
  rw [hrow] at hcheck
  exact edgeCheck_sound rank out u v (List.all_eq_true.mp hcheck v.val hmem)

#print axioms edgeCheck_sound
#print axioms computed_edge_rank
end UniformSixRelaxationProbe.StationaryTripleRankChecksCore
