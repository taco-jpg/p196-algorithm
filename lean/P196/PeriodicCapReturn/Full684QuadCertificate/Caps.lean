import P196.PeriodicCapReturn.Full684QuadCertificate.Soundness
import P196.PeriodicCapReturn.RightAllCutsHeadDescent

/-! The exact final use of the still-required numerical certificate proofs.
No checkB equation is asserted in this module. -/
namespace PeriodicCapReturn.Full684QuadCertificate
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem no_right_caps_of_three_checks (C : Fin 3 → Certificate)
    (hcheck : ∀ s : Fin 3,
      checkB (C s) s.val (rootsFromPairs (RightRootSixteen.rootPairs s.val))=true) :
    ∀ (s : Fin 3) (R : Nat → List Nat),
      ¬RightCaps 684 (fun t => tile t s.val) R := by
  apply RightAllCutsHeadDescent.no_caps_of_quad_head_forcing
  intro s p hcycle hroot
  exact checkB_forces_head_of_pair_filter (C s) s.val
    (RightRootSixteen.rootPairs s.val) (hcheck s) p hcycle hroot

#print axioms no_right_caps_of_three_checks
end PeriodicCapReturn.Full684QuadCertificate
