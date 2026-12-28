import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual

/-!
SOURCE_ONLY_UNCOMPILED. The complete original CommonFrame/K3NotNine domain
is retained. The same actual earlier-history witness is used throughout.
The returned outer11/three-nongrowing arm loses only the second coefficient14.
No canonical7 prefix, future ZERO choice, or global196 exclusion is asserted.
The predecessor lower bound is under current duplicate/ownership review.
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

private theorem scalar_window (digit c value : Nat)
    (hd : digit ≤ 9) (he : digit + 10*c = value) :
    10*c ≤ value ∧ value ≤ 9+10*c := by
  omega

private theorem low_window (q : Nat → Nat) (i : Nat) :
    10*carry q (i+1) ≤ q i+carry q i ∧
      q i+carry q i ≤ 9+10*carry q (i+1) := by
  exact scalar_window (output q i) (carry q (i+1))
    (q i+carry q i) (output_bounded q i) (column_equation q i)

private theorem reflected_window (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    10*backCarry q L i ≤ q i+backCarry q L (i+1) ∧
      q i+backCarry q L (i+1) ≤ 9+10*backCarry q L i := by
  exact scalar_window (backOutput q L i) (backCarry q L i)
    (q i+backCarry q L (i+1))
    (output_bounded q (L-1-i))
    (back_column_equation q L i ha.2.2.2.1 hi)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem scalar_outer_one (a c : Nat)
    (ha : 0<a) (hc : c≤1) (he : 1+10*c=a+1) :
    a=10 ∧ c=1 := by
  omega

private theorem scalar_second_nine (a c b n : Nat)
    (hc : c≤1) (hb : b≤1) (hn : n≤1)
    (hBackLow : 10*b≤a+n) (hBackHigh : a+n≤9+10*b)
    (he : 9+10*(c+1)=a+10+1+b) :
    (a=8 ∧ c=0 ∧ b=0) ∨ (a=17 ∧ c=1 ∧ b=1) := by
  have hCCases : c=0 ∨ c=1 := by omega
  have hBCases : b=0 ∨ b=1 := by omega
  rcases hCCases with hC0 | hC1 <;>
    rcases hBCases with hB0 | hB1 <;> omega

private theorem scalar_seven_after_eight_false (a c b : Nat)
    (hLow : 10*c≤a)
    (he : 7+10*c=a+8+b) : False := by
  omega

private theorem scalar_seven_after_seventeen (a c b : Nat)
    (hc : c≤1) (hLow : 10*c≤a+1)
    (he : 7+10*(c+1)=a+17+1+b) :
    a=9 ∧ c=1 ∧ b=0 := by
  omega

private theorem scalar_fourth_large (u a c b : Nat)
    (hLow : 10*c≤a+1)
    (he : u+10*c=a+9+1+b) :
    9≤u := by
  omega

private theorem scalar_remove_fourteen (z : Nat)
    (hz : Remaining z) (hNo : z≠14) :
    z∈[0,2,3,9,11] := by
  simp only [Remaining, List.mem_cons, List.mem_singleton] at hz
  simp only [List.mem_cons, List.mem_singleton]
  omega

/-- An actual one-step output beginning1,9,7 has fourth coefficient at least9.
The source is a single admissible word; all low/reflected carries are its own. -/
private theorem output_one_nine_seven_fourth_large
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 4≤N)
    (h0 : nextColumns a N 0=1)
    (h1 : nextColumns a N 1=9)
    (h2 : nextColumns a N 2=7) :
    9≤nextColumns a N 3 := by
  have hFinal := carry_bounded a N ha.2.2.1 N (Nat.le_refl N)
  have hGrow : carry a N=1 := by
    by_cases hZero : carry a N=0
    · have hOuter := DecimalPrefixObstruction.no_overflow_outer_ge_two a N ha hZero
      rw [h0] at hOuter
      omega
    · omega
  have hOuter := next_column_overflow_outer a N ha.1 hGrow
  rw [h0] at hOuter
  have hLowOneBound := carry_bounded a N ha.2.2.1 1 (by omega)
  obtain ⟨hA0,hLow1⟩ := scalar_outer_one (a 0) (carry a 1)
    ha.2.1 hLowOneBound hOuter
  have hBack0 : backCarry a N 0=1 := by
    simpa only [backCarry, Nat.sub_zero] using hGrow
  have hOne := growing_balance a N 1 ha (by decide) (by omega) hGrow
  change nextColumns a N 1+10*(carry a 2+backCarry a N 0)=
    a 1+a 0+carry a 1+backCarry a N 1 at hOne
  rw [h1,hBack0,hA0,hLow1] at hOne
  have hBackOne := reflected_window a N 1 ha (by omega)
  have hLowTwoBound := carry_bounded a N ha.2.2.1 2 (by omega)
  have hBackOneBound := backCarry_bounded a N 1 ha.2.2.1
  have hBackTwoBound := backCarry_bounded a N 2 ha.2.2.1
  have hSecond := scalar_second_nine (a 1) (carry a 2)
    (backCarry a N 1) (backCarry a N 2) hLowTwoBound
    hBackOneBound hBackTwoBound hBackOne.1 hBackOne.2 hOne
  have hTwo := growing_balance a N 2 ha (by decide) (by omega) hGrow
  change nextColumns a N 2+10*(carry a 3+backCarry a N 1)=
    a 2+a 1+carry a 2+backCarry a N 2 at hTwo
  rw [h2] at hTwo
  have hLowTwo := (low_window a 2).1
  rcases hSecond with ⟨hA1,hLow2,hBack1⟩ | ⟨hA1,hLow2,hBack1⟩
  · rw [hA1,hLow2,hBack1] at hTwo
    rw [hLow2] at hLowTwo
    simp only [Nat.add_zero] at hTwo hLowTwo
    exact (scalar_seven_after_eight_false (a 2) (carry a 3)
      (backCarry a N 2) hLowTwo hTwo).elim
  · rw [hA1,hLow2,hBack1] at hTwo
    rw [hLow2] at hLowTwo
    have hLowThreeBound := carry_bounded a N ha.2.2.1 3 (by omega)
    obtain ⟨hA2,hLow3,hBack2⟩ :=
      scalar_seven_after_seventeen (a 2) (carry a 3)
        (backCarry a N 2) hLowThreeBound hLowTwo hTwo
    have hThree := growing_balance a N 3 ha (by decide) (by omega) hGrow
    change nextColumns a N 3+10*(carry a 4+backCarry a N 2)=
      a 3+a 2+carry a 3+backCarry a N 3 at hThree
    rw [hA2,hLow3,hBack2] at hThree
    simp only [Nat.add_zero] at hThree
    have hLowThree := (low_window a 3).1
    rw [hLow3] at hLowThree
    exact scalar_fourth_large (nextColumns a N 3) (a 3)
      (carry a 4) (backCarry a N 3) hLowThree hThree

/-- Complete original global domain and complete prior result are retained.
The new conclusion applies to every SAME earlier-history witness already
supplied by that result. It removes only14 in the outer11/three-NG arm. -/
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
