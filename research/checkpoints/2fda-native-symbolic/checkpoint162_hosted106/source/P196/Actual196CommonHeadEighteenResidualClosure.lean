import P196.Actual196CommonHeadEighteenCertificate
import P196.Actual196CommonHeadEighteenResidualRows

/-!
SOURCE_ONLY_NATIVE_PENDING.
Certify the three newly closed nodes from the saved post17 graph update.
The seventeen saved inverse rows are supplied by the preceding module;
only the additional singleton row below is newly checked here.
The four original head18 residual roots remain open.
-/
namespace Actual196CommonHeadEighteenResidualClosure

open SevenColumn Actual196SourceNineE8HighFourthCertificate
open Actual196CommonHeadEighteenCertificate
open Actual196CommonHeadEighteenResidualRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem residual_path_dead :
    SixAncestorDead [1,3,5,17,10,6] ∧
    SixAncestorDead [2,6,11,15,1,14] ∧
    SixAncestorDead [4,13,3,11,4,8] := by
  have h0 : SixAncestorDead [1,3,5,17,10,6] := by
    apply SixAncestorDead.step
    · unfold BreaksSixReflection
      decide +kernel
    · intro s hs
      have hprev := new_residual_rows.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hprev] at hs
      cases hs
  have h1 : SixAncestorDead [2,6,11,15,1,14] := by
    apply SixAncestorDead.step
    · unfold BreaksSixReflection
      decide +kernel
    · intro s hs
      have hprev := new_frontier_rows.2.2.2.2
      rw [hprev] at hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rw [hs]
      exact h0
  have h2 : SixAncestorDead [4,13,3,11,4,8] := by
    apply SixAncestorDead.step
    · unfold BreaksSixReflection
      decide +kernel
    · intro s hs
      have hprev : prefixPredecessors [4,13,3,11,4,8]=[[2,6,11,15,1,14]] := by
        decide +kernel
      rw [hprev] at hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rw [hs]
      exact h1
  exact ⟨h0,h1,h2⟩

#print axioms residual_path_dead

end Actual196CommonHeadEighteenResidualClosure
