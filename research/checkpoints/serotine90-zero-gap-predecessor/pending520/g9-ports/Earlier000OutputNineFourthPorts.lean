import P196.Direct196Nongrowth.Earlier000FourthOutputNine

/-! SOURCE_ONLY_UNCOMPILED compatibility wrapper.
The complete prior four-profile result is reused from source98cf643e.
No repeated scalar case proof is retained in this selected source. -/
namespace P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000FourthOutputNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

def OutputNineFourthPorts (a b c x y z : Nat) : Prop :=
    (a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 12 ∧ b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 13 ∧ b = 6 ∧ c = 14 ∧ x = 0 ∧ y = 1 ∧ z = 1) ∨
    (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1)

theorem output_nine_fourth_ports
    (a b c g x y z : Nat)
    (hP : FourthNineProfiles a b c g x y z) (hNine : g = 9) :
    FourthNineProfiles a b c g x y z ∧ OutputNineFourthPorts a b c x y z := by
  have hP9 : FourthNineProfiles a b c 9 x y z := by
    simpa only [hNine] using hP
  refine ⟨hP, ?_⟩
  simpa only [OutputNineFourthPorts, OutputNineProfiles] using
    (fourth_output_nine_profiles a b c x y z hP9).2

#print axioms output_nine_fourth_ports
end P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
