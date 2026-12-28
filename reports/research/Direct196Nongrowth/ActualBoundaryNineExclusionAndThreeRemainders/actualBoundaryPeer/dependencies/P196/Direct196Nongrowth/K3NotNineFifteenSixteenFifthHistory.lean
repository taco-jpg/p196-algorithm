import P196.Direct196Nongrowth.K3NotNineFifteenSixteenFourthProfiles
import P196.Direct196Nongrowth.ElevenFifthSamePredecessors

/-! SOURCE_ONLY_UNCOMPILED. Retain the whole original8 parent at SAME p,L.
All seven G3sixteen profiles gain two SAME actual canonical predecessors.
The new fifth-history extension handles only the previously uncovered r4/r9. -/
namespace Direct196Nongrowth.K3NotNineFifteenSixteenFifthHistory
open Direct196Nongrowth.K3NotNineFifteenSixteenFourthProfiles
open P196.Direct196Nongrowth.ElevenFifthSamePredecessors
open Direct196Nongrowth.K3NotNineFifteenSixteenNextHigh
open Direct196Nongrowth.K3NotNineFifteenSeventeenTenProfiles
open P196.Direct196Nongrowth.NongrowingFourteenNextHigh
open Direct196Nongrowth.K3NotNineFifteenSeventeenCorrelations
open P196.Direct196Nongrowth.GrowingSeventeenFourthProfiles
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineFifteenFourthProfiles
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
open Direct196Nongrowth.K3NotNineFifteenElevenFuture
open Direct196Nongrowth.K3NotNineFifteenElevenFourth
open Direct196Nongrowth.K3NotNineFifteenSeventeenNextNonNine
open Direct196Nongrowth.K3NotNineFifteenSeventeenOriginal24
open P196.Direct196Nongrowth.Original24SevenEightCorrelations
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def ActualFifthPredecessors (t L : Nat) (p : Nat → Nat) : Prop :=
  ∃ (a b : Nat → Nat) (V H : Nat),
    Canonical (orbit 196 ((t - 6) - 2)) a V ∧
    Canonical (orbit 196 ((t - 6) - 1)) b H ∧
    FifthHistory a b V H L (columnSum p L 4)

theorem global_not_nine_fifteen_sixteen_fifth_history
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
          q.d = p ∧ q.L = L ∧ q.r = columnSum p L 4) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 17 →
        ∃ q : Original24Inputs (t - 6),
          q.d = p ∧ q.L = L ∧ q.r = columnSum p L 4 ∧
          CorrelatedOriginal24History q ∧ SevenEightCorrelation q) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 17 →
        ∃ q : Original24Inputs (t - 6),
          q.d = p ∧ q.L = L ∧ q.r = columnSum p L 4 ∧
          CorrelatedOriginal24History q ∧ SevenEightCorrelation q ∧
          SeventeenTenProfiles (columnSum p L) L ∧
          (∀ i, i < ell →
            nextColumns (Q (columnSum p L) L) L i = columnSum e ell i)) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        SixteenNextHigh (columnSum e ell) ell) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        SixteenSevenProfiles (columnSum p L) L ∧
        (∀ i, i < ell →
          nextColumns (Q (columnSum p L) L) L i = columnSum e ell i)) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        ActualFifthPredecessors t L p) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
      hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch,
      hTenBranch, hSixteenBranch, hSevenBranch⟩ :=
    global_not_nine_fifteen_sixteen_fourth_profiles t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
    hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch,
    hTenBranch, hSixteenBranch, hSevenBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen
  have hSeven := hSevenBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen
  have hRows := hSeven.1.2.2.2
  have hCases : (columnSum p L 4 = 4 ∨ columnSum p L 4 = 9) ∨
      (5 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 8) := by
    rcases hRows with h | h | h | h | h | h | h
    all_goals
      have hHead := (List.cons.inj h).1
      omega
  rcases hHistory with ⟨hp, hL, _, _, _, _, _, hTail⟩
  have hPrefix : ThreeZeroPrefix (columnSum p L) L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  have hCurrent : [columnSum p L 0, columnSum p L 1, columnSum p L 2,
      columnSum p L 3, columnSum p L 4] =
      [1,7,15,11,columnSum p L 4] := by
    simp only [hPrefix.1, hPrefix.2.1, hFifteen, hThird]
  have hTime : 5 ≤ t - 6 := by
    have hTime0 := hCommon.1
    omega
  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists
    (orbit 196 ((t - 6) - 2))
    (DecimalDigits.orbit_positive 196 (by decide) ((t - 6) - 2))
  obtain ⟨b, H, hb⟩ := DecimalDigits.canonical_exists
    (orbit 196 ((t - 6) - 1))
    (DecimalDigits.orbit_positive 196 (by decide) ((t - 6) - 1))
  refine ⟨a, b, V, H, ha, hb, ?_⟩
  rcases hCases with hBoundary | ⟨hr0, hr1⟩
  · exact numeric_after_five_four_or_nine 196 (t - 6) (by decide) hTime
      a b p V H L (columnSum p L 4) ha hb hp (by omega) hBoundary hCurrent
  · exact numeric_after_five 196 (t - 6) (by decide) hTime
      a b p V H L (columnSum p L 4) ha hb hp (by omega) hr0 hr1 hCurrent

#print axioms global_not_nine_fifteen_sixteen_fifth_history
end Direct196Nongrowth.K3NotNineFifteenSixteenFifthHistory
