import P196.Boundaries.UniformCaps.UniformCapAccounting.LeftForced

namespace N76UniformCapAccounting
open Agent2Exterior
set_option Elab.async false
set_option maxHeartbeats 400000

/-- The cap-width dependence is exactly parity; the numeric certificate can
therefore prune every odd-width returning cap, with no width bound. -/
theorem rightPhaseResidue_same_parity (w z r t : Nat) (h : w%2=z%2) :
    rightPhaseResidue w r t=rightPhaseResidue z r t := by
  have hp : paritySign w=paritySign z := by
    rw [PaperMod11.paritySign_mod,PaperMod11.paritySign_mod,h]
  simp only [rightPhaseResidue,phaseChargeOffset,hp]

theorem leftPhaseResidue_same_parity (w z r t : Nat) (h : w%2=z%2) :
    leftPhaseResidue w r t=leftPhaseResidue z r t := by
  have hp : paritySign w=paritySign z := by
    rw [PaperMod11.paritySign_mod,PaperMod11.paritySign_mod,h]
  simp only [leftPhaseResidue,leftPhaseChargeOffset,hp]

#print axioms rightPhaseResidue_same_parity
#print axioms leftPhaseResidue_same_parity
end N76UniformCapAccounting
