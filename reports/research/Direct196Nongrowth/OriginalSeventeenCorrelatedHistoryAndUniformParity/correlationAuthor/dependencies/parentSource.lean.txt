import P196.Direct196Nongrowth.K3NotNineFifteenSeventeenNextNonNine
import P196.Direct196Nongrowth.NongrowingReflectedZeroOneOneHighExit
import P196.Direct196Nongrowth.Original24FromCurrentPrefix

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete original eight-premise result and SAME p,L.
In its U3eleven/G3seventeen arm the actual current coefficient lies in7..8.
The Original24 record retains that current row, width and coefficient;
no selected-r6 antecedent or universal seed supply is introduced. -/
namespace Direct196Nongrowth.K3NotNineFifteenSeventeenOriginal24
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineFifteenFourthProfiles
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
open Direct196Nongrowth.K3NotNineFifteenElevenFuture
open Direct196Nongrowth.K3NotNineFifteenElevenFourth
open Direct196Nongrowth.K3NotNineFifteenSeventeenNextNonNine
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def SeventeenFourth (u : Nat → Nat) (L : Nat) : Prop :=
  7 ≤ u 4 ∧ u 4 ≤ 8 ∧ 15 ≤ T u L 4 ∧ 10 ≤ R u L 4 ∧
  carry u 5 = 0 ∧ carry (T u L) 5 = 1 ∧ carry (R u L) 5 = 1 ∧
  T u L 4 = 2 * u 4 + 1 + carry u (L - 5) ∧
  R u L 4 + 20 = 2 * T u L 4 + carry (T u L) (L - 5) ∧
  Q u L 4 + 20 = 2 * R u L 4 + carry (R u L) (L - 5)

theorem global_not_nine_fifteen_seventeen_original24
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
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        ((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → ElevenFuture (columnSum p L) L e ell) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → ElevenFourth (columnSum p L) L) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        Q (columnSum p L) L 3 = 17 → Q (columnSum p L) L 4 ≠ 9) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 17 →
        SeventeenFourth (columnSum p L) L ∧
        ∃ q : Original24Inputs (t - 6),
          q.d = p ∧ q.L = L ∧ q.r = columnSum p L 4) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
      hFourthBranch, hNotNineBranch⟩ :=
    global_not_nine_fifteen_seventeen_next_ne_nine t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
    hFourthBranch, hNotNineBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird hSeventeen
  have hOld := hOldBranch hEleven hcU hcT hcR hTwo hFifteen
  have hFuture := hFutureBranch hEleven hcU hcT hcR hTwo hFifteen hThird
  have hNotNine := hNotNineBranch hEleven hcU hcT hcR hTwo hFifteen hSeventeen
  rcases hHistory with ⟨hp, hL, _, _, _, _, _, hTail⟩
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hT : Admissible L (T u L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hContinuation : FifteenContinuation u L := hOld.1.1.1.1.1.1.1
  have hPrefix : ThreeZeroPrefix u L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  rcases hFuture with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTLow, hCases⟩
  have hLow : carry u 4 = 1 ∧ carry (T u L) 4 = 0 ∧ carry (R u L) 4 = 0 :=
    ⟨hContinuation.1, hTLow, hContinuation.2.1⟩
  have hG17 : Q u L 3 = 17 := hSeventeen
  have hReflected : carry u (L - 4) = 0 ∧
      carry (T u L) (L - 4) = 1 ∧ carry (R u L) (L - 4) = 1 := by
    rcases hCases with ⟨hU, hTBack, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩
    · exact ⟨hU, hTBack, by omega⟩
    · omega
  have hNew : SeventeenFourth u L :=
    P196.Direct196Nongrowth.NongrowingReflectedZeroOneOneHighExit.nongrowing_reflected_zero_one_one_high_exit
      u (T u L) (R u L) L 4 hu hT hR (by omega)
      hcU hcT hcR rfl rfl hLow hReflected hNotNine
  have hCurrent : [columnSum p L 0, columnSum p L 1, columnSum p L 2,
      columnSum p L 3, columnSum p L 4] = [1,7,15,11,u 4] := by
    change [u 0, u 1, u 2, u 3, u 4] = [1,7,15,11,u 4]
    have hU2 : u 2 = 15 := hFifteen
    have hU3 : u 3 = 11 := hThird
    rw [hPrefix.1, hPrefix.2.1, hU2, hU3]
  obtain ⟨q, hdEq, hLEq, hrEq⟩ :=
    P196.Direct196Nongrowth.Original24FromCurrentPrefix.original24_inputs_of_current_prefix
      (t - 6) L (u 4) p hp (by omega) (by have h := hNew.1; omega)
      hNew.2.1 hCurrent
  exact ⟨hNew, q, hdEq, hLEq, hrEq⟩

#print axioms global_not_nine_fifteen_seventeen_original24
end Direct196Nongrowth.K3NotNineFifteenSeventeenOriginal24
