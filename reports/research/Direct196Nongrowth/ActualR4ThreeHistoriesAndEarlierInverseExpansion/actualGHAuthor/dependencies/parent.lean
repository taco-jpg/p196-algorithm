import P196.Direct196Nongrowth.K3NotNineFifteenSixteenFifthNotNine
import P196.Direct196Nongrowth.BoundaryFourRankReuse
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-! SOURCE_ONLY_UNCOMPILED. Retain the whole original8 result and SAME fifth-history witnesses. The r4 branch excludes five imported nongrowing parents, then reuses existing numeric_after_six_remaining on the SAME F,A to retain its exact three growing options. No earlier exclusion or inverse computation is repeated. -/
namespace Direct196Nongrowth.K3NotNineFifteenSixteenFourGrowing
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
open Direct196Nongrowth.K3NotNineFifteenSixteenFifthHistory
open Direct196Nongrowth.FifthBoundaryPredecessors
open SevenColumnProjection
open Direct196Nongrowth.K3NotNineFifteenSixteenBoundaryEarlier
open P196.Direct196Nongrowth.BoundaryNineRankReuse
open Direct196Nongrowth.K3NotNineFifteenSixteenFifthNotNine
open P196.Direct196Nongrowth.BoundaryFourRankReuse

/-- The r4 conclusion retains the same actual A,E,F witnesses. The three
F words are exactly the existing EarlierFiveAncestryCuts remaining case. -/
def ActualFourGrowingEarlier (t L : Nat) (p : Nat → Nat) : Prop :=
  ∃ (a b : Nat → Nat) (V H : Nat) (f : Nat → Nat) (N : Nat),
    Canonical (orbit 196 ((t - 6) - 2)) a V ∧
    Canonical (orbit 196 ((t - 6) - 1)) b H ∧
    FifthHistory a b V H L (columnSum p L 4) ∧
    Canonical (orbit 196 ((t - 6) - 3)) f N ∧
    27 ≤ V ∧ 26 ≤ N ∧
    nextWidth (columnSum f N) N = V ∧
    (∀ i, i < V →
      nextColumns (columnSum f N) N i = columnSum a V i) ∧
    (wordPrefix (columnSum a V) 5, wordPrefix (columnSum f N) 5) ∈
      boundaryPairs ∧
    wordPrefix (columnSum a V) 5 = [9,16,11,9,11] ∧
    wordPrefix (columnSum f N) 5 ∈
      [[18,7,4,5,6], [18,16,13,5,6], [18,16,13,5,15]] ∧
    columnSum f N 0 = 18 ∧ carry (columnSum f N) N = 1 ∧ V = N + 1

private theorem four_boundary_target
    (p q : List Nat)
    (hp : p ∈ [[9,16,2,0,2], [9,16,2,0,11],
      [9,16,11,0,2], [9,16,11,0,11], [9,16,11,9,11]])
    (hPair : (p, q) ∈ boundaryPairs) (hNot : q ∉ fourParents) :
    p = [9,16,11,9,11] := by
  have hChecked : boundaryPairs.all
      (fun pq => decide
        (pq.1 ∈ [[9,16,2,0,2], [9,16,2,0,11],
          [9,16,11,0,2], [9,16,11,0,11], [9,16,11,9,11]] →
         pq.2 ∉ fourParents → pq.1 = [9,16,11,9,11])) = true := by
    decide
  have h := of_decide_eq_true
    ((List.all_eq_true.mp hChecked) (p, q) hPair)
  exact h hp hNot

theorem global_not_nine_fifteen_sixteen_four_growing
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
        ActualFifthPredecessors t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        ActualFifthBoundaryEarlier t L p) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 ≠ 9) ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        columnSum p L 3 = 11 → Q (columnSum p L) L 3 = 16 →
        columnSum p L 4 = 4 → ActualFourGrowingEarlier t L p) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
      hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch,
      hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch,
      hNoNineBranch⟩ :=
    global_not_nine_fifteen_sixteen_fifth_not_nine
      t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
    hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch,
    hTenBranch, hSixteenBranch, hSevenBranch, hFifthBranch, hBoundaryBranch,
    hNoNineBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour
  obtain ⟨a, b, V, H, ha, hb, hFifth, hBoundary⟩ :=
    hBoundaryBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen
  obtain ⟨f, N, hf, hVLarge, hNLarge, hWidth, hSame, hPair, hNineOuter⟩ :=
    hBoundary (Or.inl hFour)
  have hFifthSaved := hFifth
  rcases hFifth with
    ⟨hV, hH, hHV, hLH, hIncoming, hEWord, hAGrow, hELow, hEBack, hAWord⟩
  change wordPrefix (columnSum a V) 5 ∈
    [[9,16,2,0,columnSum p L 4-2], [9,16,2,0,columnSum p L 4+7],
      [9,16,11,0,columnSum p L 4-2], [9,16,11,0,columnSum p L 4+7],
      [9,16,11,9,columnSum p L 4+7]] at hAWord
  have hFourTarget : wordPrefix (columnSum a V) 5 ∈
      [[9,16,2,0,2], [9,16,2,0,11], [9,16,11,0,2],
        [9,16,11,0,11], [9,16,11,9,11]] := by
    simpa [hFour] using hAWord
  have hTime : 3 ≤ (t - 6) - 3 := by
    have hTime0 := hCommon.1
    omega
  have hNot : wordPrefix (columnSum f N) 5 ∉ fourParents :=
    numeric_after_three_no_four_parent
      196 ((t - 6) - 3) (by decide) hTime f N hf (by omega)
  have hAExact := four_boundary_target (wordPrefix (columnSum a V) 5)
    (wordPrefix (columnSum f N) 5) hFourTarget hPair hNot
  have hTimeA : 6 ≤ (t - 6) - 2 := by
    have hTime0 := hCommon.1
    omega
  have hPrevious : ((t - 6) - 2) - 1 = (t - 6) - 3 := by omega
  have hfPrevious :
      Canonical (orbit 196 (((t - 6) - 2) - 1)) f N := by
    rw [hPrevious]
    exact hf
  obtain ⟨hN0, hFWord, hGrow, hVWidth⟩ :=
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_after_six_remaining
      196 ((t - 6) - 2) (by decide) hTimeA f a N V hfPrevious ha (by omega)
      [9,16,11,9,11] [[18,7,4,5,6], [18,16,13,5,6], [18,16,13,5,15]]
      (by decide) hAExact
  have hFOuter : columnSum f N 0 = 18 := by
    have hWordCases := hFWord
    simp only [List.mem_cons, List.mem_singleton] at hWordCases
    rcases hWordCases with h | h | h
    all_goals
      have hHead := congrArg (fun w : List Nat => w.headD 0) h
      change columnSum f N 0 = 18 at hHead
      exact hHead
  exact ⟨a, b, V, H, f, N, ha, hb, hFifthSaved, hf, hVLarge, hNLarge,
    hWidth, hSame, hPair, hAExact, hFWord, hFOuter, hGrow, hVWidth⟩

#print axioms global_not_nine_fifteen_sixteen_four_growing
end Direct196Nongrowth.K3NotNineFifteenSixteenFourGrowing
