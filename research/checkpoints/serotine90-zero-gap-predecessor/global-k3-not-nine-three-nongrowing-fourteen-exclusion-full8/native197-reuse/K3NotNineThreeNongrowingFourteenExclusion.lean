import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual
import P196.Direct196Nongrowth.IncomingOneNineSevenFourthLower

/-!
SOURCE_ONLY_UNCOMPILED. The complete original CommonFrame/K3NotNine domain
is retained. The same actual earlier-history witness is used throughout.
The returned outer11/three-nongrowing arm loses only the second coefficient14.
No canonical7 prefix, future ZERO choice, or global196 exclusion is asserted.
The predecessor lower bound is imported from the exact compiled full7 module.
The original8 public statement and proof remain literal; this consumer is uncompiled.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingFourteenExclusion

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenConsequence

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_remove_fourteen (z : Nat)
    (hz : Remaining z) (hNo : z≠14) :
    z∈[0,2,3,9,11] := by
  simp only [Remaining, List.mem_cons, List.mem_singleton] at hz
  simp only [List.mem_cons, List.mem_singleton]
  omega

private theorem output_one_nine_seven_fourth_large
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 4≤N)
    (h0 : nextColumns a N 0=1)
    (h1 : nextColumns a N 1=9)
    (h2 : nextColumns a N 2=7) :
    9≤nextColumns a N 3 := by
  exact P196.Direct196Nongrowth.IncomingOneNineSevenFourthLower.incoming_one_nine_seven_fourth_lower
    a N ha hN h0 h1 h2

theorem global_not_nine_three_nongrowing_without_fourteen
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
      columnSum g W 1∈[0,2,3,9,11] := by
  have hOld := global_not_nine_earlier_history t ell W d e g hCommon hK3
  refine ⟨hOld,?_⟩
  intro p L hHistory hEleven hcU hcT hcR
  let u := columnSum p L
  rcases hHistory with ⟨hp,hL,hWidth,hMap,_hFive,_hFour,_hOuter,hFuture⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp
  have hResidual := hFuture hEleven hcU hcT hcR
  have hNoFourteen : columnSum g W 1≠14 := by
    intro hFourteen
    obtain ⟨hU1,hU2,_hT2,_hR2,_hQ2,hUHigh,hTHigh,_hRHigh⟩ :=
      hResidual.2.2 hFourteen
    have hCT : carry (nextColumns u L) L=0 := hcT
    have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
    have hWidthZero : (iterPairs u L 3).1=L := by
      simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
    have hWL : W=L := by omega
    have hQMap : ∀ i, i<L → Q u L i=columnSum g W i := by
      intro i hi
      have hm := hMap i (by omega)
      simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
    have hQEleven : Q u L 0=11 := (hQMap 0 (by omega)).trans hEleven
    have hU0 : u 0=1 :=
      (outer_chain u L hu (by omega) hcU hcT hcR hQEleven).1
    have hUpper : u 3≤4 :=
      fourteen_fourth_small u L hu (by omega) hcU hcT hcR
        hQEleven hU1 hU2 hUHigh hTHigh
    obtain ⟨a,N,ha,hLower,_⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds (t-7)
    have ht : 110≤t := hCommon.1
    have hN : 4≤N := by omega
    let A := columnSum a N
    have hA : Admissible N A :=
      NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
    have hpStep : Canonical (step (orbit 196 (t-7))) p L := by
      change Canonical (orbit 196 (t-7+1)) p L
      rw [show t-7+1=t-6 by omega]
      exact hp
    obtain ⟨b,hb,hRep⟩ := representation_next
      (orbit 196 (t-7)) a A N ha (fun _ _ => rfl)
    obtain ⟨hNL,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep
    have hActualMap : ∀ i, i<L → nextColumns A N i=u i := by
      intro i hi
      exact (hRep i (by omega)).symm.trans (hSame i (by omega))
    have hLowerFourth := output_one_nine_seven_fourth_large A N hA hN
      ((hActualMap 0 (by omega)).trans hU0)
      ((hActualMap 1 (by omega)).trans hU1)
      ((hActualMap 2 (by omega)).trans hU2)
    rw [hActualMap 3 (by omega)] at hLowerFourth
    omega
  exact scalar_remove_fourteen (columnSum g W 1) hResidual.1 hNoFourteen

#print axioms global_not_nine_three_nongrowing_without_fourteen

end Direct196Nongrowth.K3NotNineThreeNongrowingFourteenExclusion
