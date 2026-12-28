import P196.Direct196Nongrowth.K3NotNineThreeExclusion
import P196.Direct196Nongrowth.K3NotNineThreeNongrowingResidualFour

/-! SOURCE_ONLY_UNCOMPILED.
Preserve the complete chosen-witness result of the original8 G1three parent.
Apply the universal residual-four restriction to that identical witness.
No new arithmetic lemma, history construction, or caller hypothesis is added.
All inherited source and runtime qualifications remain. -/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingResidualZeroTwoNine
open Lychrel196 DecimalDigits FoldedDecimal
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Direct196Nongrowth.K3NotNineThreeExclusion
set_option autoImplicit false
set_option Elab.async false

theorem global_not_nine_three_nongrowing_residual_zero_two_nine
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      RetainedEarlierFifteen t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 ≠ 3) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 ∈ [0,2,9]) := by
  obtain ⟨hHead,p,L,hRetained,hNoThree⟩ :=
    P196.Direct196Nongrowth.K3NotNineThreeExclusion.global_not_nine_three_zero_ne_three
      t ell W d e g hCommon hK3
  have hFour :=
    Direct196Nongrowth.K3NotNineThreeNongrowingResidualFour.global_not_nine_three_nongrowing_residual_four
      t ell W d e g hCommon hK3
  refine ⟨hHead,p,L,hRetained,hNoThree,?_⟩
  intro hG0 hCU hCT hCR
  have hList := hFour.2 p L hRetained.1 hG0 hCU hCT hCR
  have hNe := hNoThree hG0 hCU hCT hCR
  simp only [List.mem_cons, List.mem_singleton] at hList ⊢
  rcases hList with h0 | h2 | h3 | h9
  · exact Or.inl h0
  · exact Or.inr (Or.inl h2)
  · exact False.elim (hNe h3)
  · exact Or.inr (Or.inr h9)

#print axioms global_not_nine_three_nongrowing_residual_zero_two_nine
end Direct196Nongrowth.K3NotNineThreeNongrowingResidualZeroTwoNine
