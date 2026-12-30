import P196.W20ScalarT240.Terminal57GlobalResidualActual
import P196.W20ScalarT240.Terminal57SevenSixActual

namespace W20ScalarT240.Terminal57GlobalSix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Future57 (rows : List (List Nat)) (base : Nat) : Prop :=
  ((rows.getD (base+57) []).getD 2 0=5 ∧
    Terminal57FiveReturnGlobal.ActualProfile rows base) ∨
  ((rows.getD (base+57) []).take 3=[8,9,7] ∧
    Terminal57SevenSix.ActualProfile rows base)

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal57GlobalResidual.ActualProfile rows base
  future57 : Future57 rows base

theorem caps_global_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ActualProfile rows base := by
  have prior := Terminal57GlobalResidual.caps_global_profile
    width rows hc base hb
  have future : Future57 rows base := by
    rcases prior.future57 with five | seven
    · exact Or.inl five
    · exact Or.inr ⟨seven.1,
        Terminal57SevenSix.profile_refined width rows hc base hb
          prior.prior.q56 seven.1 seven.2⟩
  exact ⟨prior,future⟩

theorem caps_phase57_global_six_residual
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    Future57 rows base :=
  (caps_global_profile width rows hc base hb).future57

#print axioms caps_global_profile
#print axioms caps_phase57_global_six_residual
end W20ScalarT240.Terminal57GlobalSix
