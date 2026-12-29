import P196.NeutralNineCap.EightBulkThirteenUpperProfile
import P196.NeutralNineCap.EightBulkSeventeenFifteenProfile
import P196.NeutralNineCap.EightBulkSixteenNinePropagation

/-! The surviving original upper C12 branch reaches one actual correlated
phase21/23/24 terminal profile. The dual even16 obstruction removes the
phase17 incoming1 alternative. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkThirteenUpperTerminalProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkThirteenUpperProfile
open NeutralNineCap.EightBulkSeventeenFifteenProfile
open NeutralNineCap.EightBulkSixteenNinePropagation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- The SAME original upper C12 branch forces terminal21 pair [2,5]. -/
theorem returning_phase_thirteen_upper_terminal_two_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6≤(R 0).length)
    (h1 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 5=15)
    (h2 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 4=3)
    (h3 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 3=7)
    (h4 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 2=7)
    (h5 : NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 1=5)
    (lower : 10≤NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 13 6) :
    tailLow k R 15 2=0 ∧ tailLow k R 16 1=1 ∧ tailLow k R 17 2=0 ∧
    tailLow k R 19 3=0 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 1=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 21 2=2 ∧
    tailLow k R 21 4=0 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 23 2=5 ∧
    tailLow k R 23 4=0 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 24 2=10 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 25 1=5 ∧
    NeutralNineCap.EightBulkLateTerminalBoundary.capCell k R 26 1=10 ∧
    tailLow k R 25 5=0 := by
  have early := returning_phase_thirteen_upper_profile
    k R hk h hw h1 h2 h3 h4 h5 lower
  rcases early with ⟨v0,l161,a161,a162,l162,a172,a173,a174,a175⟩
  have g0 := returning_phase_sixteen_nine_five_low_one_obstruction
    k R hk h hw a161 a162 l161
  have late := returning_phase_seventeen_fifteen_correlated_profile
    k R hk h hw a172 a173 a174 a175
  rcases late with ⟨m0,last21,survivors,last25,last26,low25⟩
  rcases survivors with two | four
  · rcases two with ⟨_,penult21,low21,penult23,low23,penult24⟩
    exact ⟨v0,l161,g0,m0,last21,penult21,low21,penult23,low23,penult24,
      last25,last26,low25⟩
  · have g1 := four.1
    omega

#print axioms returning_phase_thirteen_upper_terminal_two_profile
end NeutralNineCap.EightBulkThirteenUpperTerminalProfile
