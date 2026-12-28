import P196.Direct196Nongrowth.K3NotNineThreeNongrowingFourteenExclusion
import P196.Direct196Nongrowth.K3NotNineThreeNongrowingElevenExclusion

/-! SOURCE_ONLY_UNCOMPILED.
Combine the two original8 restrictions using their universal SAME-history
consequents. Both full parent results remain source-only dependencies.
This file adds no predecessor argument or caller hypothesis. -/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingResidualFour
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem global_not_nine_three_nongrowing_residual_four
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1∈[0,2,3,9] := by
  have hWithoutFourteen :=
    Direct196Nongrowth.K3NotNineThreeNongrowingFourteenExclusion.global_not_nine_three_nongrowing_without_fourteen
      t ell W d e g hCommon hK3
  have hWithoutEleven :=
    Direct196Nongrowth.K3NotNineThreeNongrowingElevenExclusion.global_not_nine_three_nongrowing_without_eleven
      t ell W d e g hCommon hK3
  refine ⟨hWithoutFourteen.1, ?_⟩
  intro p L hHistory hEleven hcU hcT hcR
  have hFirst := hWithoutFourteen.2 p L hHistory hEleven hcU hcT hcR
  have hSecond := hWithoutEleven.2 p L hHistory hEleven hcU hcT hcR
  simp only [List.mem_cons, List.mem_singleton] at hFirst hSecond ⊢
  omega

#print axioms global_not_nine_three_nongrowing_residual_four
end Direct196Nongrowth.K3NotNineThreeNongrowingResidualFour
