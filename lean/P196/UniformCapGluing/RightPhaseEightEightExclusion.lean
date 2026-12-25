import P196.UniformCapGluing.RightPhaseEightEightCut
import P196.UniformCapGluing.RightPhaseEightPair179

/-!
Composition of the separately proposed q8 structure and actual pair(17,9)
exclusion. This closes phase6 third8 under the original standalone Right228
premises, without a global rank certificate or the missing Check019 file.
No acceptance is claimed until all new dependencies and this consumer pass
their canonical compilation and official kernel replay gates.
-/
namespace N76RightPhaseEightEightExclusion
open N76UniformCapGluing N76RightInteriorCoherence
open N76RightPhaseEightEightCut N76RightPhaseEightPair179
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- The original root22/head17 branch cannot have phase6 third8. -/
theorem right228_root22_head17_phase6_third_ne_eight
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (W : List Nat) (hroot : R 0=2::2::W)
    (head8 : coeff (R 8) 0=17) :
    coeff (R 6) 2≠8 := by
  intro eight
  have facts := right228_root22_head17_phase6_eight_structure
    R h hw W hroot head8 eight
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    exact Nat.le_trans (by decide : 3≤4) (hw p)
  exact right228_phase8_ne_17_9 R h hw3 ⟨head8,facts.2.2⟩

#print axioms right228_root22_head17_phase6_third_ne_eight
end N76RightPhaseEightEightExclusion
