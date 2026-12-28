import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual
import P196.Direct196Nongrowth.NongrowingOneOneReflectedEndsMinimum
import P196.Direct196Nongrowth.ActualIncomingOneSevenSixteen

/-!
SOURCE_ONLY_UNCOMPILED. The SAME actual earlier row cannot take the
sixteen branch of ThreeZeroPrefix. No selected seed is assumed or supplied.
All old original-domain results and complements remain explicit.
Inherited head/forward and draft-import qualifications are retained.
-/
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
namespace P196.Direct196Nongrowth.K3NotNineSixteenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def FifteenThirdRow (u : Nat → Nat) (L : Nat) : Prop :=
  u 2 = 15 ∧ T u L 2 = 11 ∧ R u L 2 = 3 ∧ Q u L 2 = 7 ∧
    carry u (L - 3) = 1 ∧ carry (T u L) (L - 3) = 0 ∧
    carry (R u L) (L - 3) = 0

theorem actual_three_zero_fifteen
    (t : Nat) (p : Nat → Nat) (L : Nat)
    (hp : Canonical (orbit 196 t) p L)
    (hL : 4 ≤ L)
    (hUNg : carry (columnSum p L) L = 0)
    (hVNg : carry (T (columnSum p L) L) L = 0)
    (hPrefix : ThreeZeroPrefix (columnSum p L) L) :
    FifteenThirdRow (columnSum p L) L := by
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 t) p L hp
  have hCU : carry u L = 0 := hUNg
  have hCV : carry (T u L) L = 0 := hVNg
  have hv : Admissible L (T u L) := by
    simpa only [T, nextWidth, hCU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hr : Admissible L (R u L) := by
    simpa only [R, nextWidth, hCV, if_true] using
      NormalizationBridge.admissible_next (T u L) L hv
  rcases hPrefix with
    ⟨hU0,hU1,hV1,hR1,hUBack1,hVBack1,hRBack1,hRows⟩
  rcases hRows with hFifteen | hSixteen
  · exact hFifteen
  · rcases hSixteen with ⟨hU16,hV13,hR7,hG16,hUBack,hVBack,hRBack⟩
    have hU2Bit := carry_bounded u L hu.2.2.1 2 (by omega)
    have hV2Bit := carry_bounded (T u L) L hv.2.2.1 2 (by omega)
    have hULow : carry u 3 = 1 := by
      change (u 2 + carry u 2) / 10 = 1
      change u 2 = 16 at hU16
      rw [hU16]
      omega
    have hVLow : carry (T u L) 3 = 1 := by
      change (T u L 2 + carry (T u L) 2) / 10 = 1
      change T u L 2 = 13 at hV13
      rw [hV13]
      omega
    have hMinimum :=
      NongrowingOneOneReflectedEndsMinimum.nongrowing_one_one_reflected_ends_minimum
        u (T u L) (R u L) L 3 hu hv hr (by omega) hCU hCV
        rfl rfl ⟨hULow,hVLow⟩ ⟨hUBack,hRBack⟩
    have hNumericPrefix : DecimalPrefixObstruction.Prefix u L 1 7 16 :=
      ⟨by omega,hU0,hU1,hU16⟩
    have hUpper := ActualIncomingOneSevenSixteen.actual196_one_seven_sixteen_fourth_bound
      t p L hp hNumericPrefix
    exfalso
    omega

/-- Original8 callers and SAME earlier witness. The new consequence stays
conditional on the exposed three-NG/outer-eleven/second-two arm. -/
theorem global_not_nine_three_zero_fifteen
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        FifteenThirdRow (columnSum p L) L) := by
  obtain ⟨hHead,p,L,hHistory⟩ :=
    global_not_nine_earlier_history t ell W d e g hCommon hK3
  refine ⟨hHead,p,L,hHistory,?_⟩
  intro hG0 hCU hCV hCR hG1
  have hZero := hHistory.2.2.2.2.2.2.2
  have hThree := (hZero hG0 hCU hCV hCR).2.1 hG1
  exact actual_three_zero_fifteen (t - 6) p L hHistory.1
    (by have hw := hHistory.2.1; omega) hCU hCV hThree

#print axioms actual_three_zero_fifteen
#print axioms global_not_nine_three_zero_fifteen
end P196.Direct196Nongrowth.K3NotNineSixteenExclusion
