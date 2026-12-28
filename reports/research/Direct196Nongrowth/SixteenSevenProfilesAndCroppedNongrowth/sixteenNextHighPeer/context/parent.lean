import P196.Direct196Nongrowth.K3NotNineFifteenSeventeenCorrelations
import P196.Direct196Nongrowth.GrowingSeventeenFourthProfiles

/-! SOURCE_ONLY_UNCOMPILED.
The whole original8 parent and SAME p,L,q correlations remain.
The actual E/Q guard is transported only through bounded coefficient maps.
The full18 supplier adds its ten rows without replaying its classification. -/
namespace Direct196Nongrowth.K3NotNineFifteenSeventeenTenProfiles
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

def SeventeenTenProfiles (u : Nat → Nat) (L : Nat) : Prop :=
  carry u 5 = 0 ∧ carry (T u L) 5 = 1 ∧ carry (R u L) 5 = 1 ∧
    carry (nextColumns (R u L) L) 4 = 1 ∧
    carry (nextColumns (R u L) L) (L - 3) = 1 ∧
    carry (nextColumns (nextColumns (R u L) L) L) 4 = 1 ∧
    nextColumns (nextColumns (R u L) L) L 4 +
      10 * (carry (nextColumns (R u L) L) 5 + 1) =
        nextColumns (R u L) L 4 + 18 + carry (nextColumns (R u L) L) (L - 4) ∧
    FourthProfiles (u 4) ((T u L) 4) ((R u L) 4) (nextColumns (R u L) L 4)
      (nextColumns (nextColumns (R u L) L) L 4)
      (carry u (L - 5)) (carry (T u L) (L - 5)) (carry (R u L) (L - 5))
      (carry (nextColumns (R u L) L) 5) (carry (nextColumns (R u L) L) (L - 4))

theorem global_not_nine_fifteen_seventeen_ten_profiles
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
            nextColumns (Q (columnSum p L) L) L i = columnSum e ell i)) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
      hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch⟩ :=
    global_not_nine_fifteen_seventeen_correlations t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,
    hFourthBranch, hNotNineBranch, hOriginal24Branch, hCorrelationBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird hSeventeen
  obtain ⟨q, hdEq, hLEq, hrEq, hCorrelations, hSevenEight⟩ :=
    hCorrelationBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSeventeen
  have hOld := hOldBranch hEleven hcU hcT hcR hTwo hFifteen
  have hFuture := hFutureBranch hEleven hcU hcT hcR hTwo hFifteen hThird
  rcases hHistory with ⟨hp, hL, hWidth, hMap, _, _, _, hTail⟩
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
  have hQ2 : Q u L 2 = 7 := by
    rcases hPrefix with ⟨_, _, _, _, _, _, _, hEither⟩
    rcases hEither with hA | hB
    · exact hA.2.2.2.1
    · have hx := hB.1
      omega
  have hCT : carry (nextColumns u L) L = 0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hWL : W = L := by
    have hZero : (iterPairs u L 3).1 = L := by
      simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
    omega
  have hQMap : ∀ i, i < L → Q u L i = columnSum g W i := by
    intro i hi
    have hm := hMap i (by omega)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  rcases hK3 with ⟨_, _, hg, hgrow, _, hfull, _⟩
  have hGrowActual : carry (columnSum g W) L = 1 := by
    simpa only [hWL] using hgrow
  have hGrowG : carry (Q u L) L = 1 :=
    (carry_congr_upto (Q u L) (columnSum g W) L hQMap L
      (Nat.le_refl L)).trans hGrowActual
  have hPrefixG : Q u L 0 = 11 ∧ Q u L 1 = 2 ∧
      Q u L 2 = 7 ∧ Q u L 3 = 17 :=
    ⟨(hQMap 0 (by omega)).trans hEleven,
      (hQMap 1 (by omega)).trans hTwo, hQ2, hSeventeen⟩
  have hNextG : ∀ i, nextColumns (Q u L) L i =
      nextColumns (columnSum g W) L i := by
    intro i
    simp only [nextColumns, hGrowG, hGrowActual, Nat.one_ne_zero, if_false,
      columnSum, reflected]
    rw [extended_congr_upto (Q u L) (columnSum g W) L hQMap i,
      extended_congr_upto (Q u L) (columnSum g W) L hQMap (L + 1 - 1 - i)]
  let a := nextColumns (Q u L) L
  have hIncomingWidth := hfull.previous.original.entry.incoming_width
  have hWidthE : L + 1 = ell := by omega
  have hEMap : ∀ i, i < ell → a i = columnSum e ell i := by
    intro i hi
    apply (hNextG i).trans
    simpa only [hWL] using hfull.previous.original.entry.incoming_columns i hi
  have hCarryMap := carry_congr_upto a (columnSum e ell) ell hEMap
  have hProfiled := hfull.previous.original.entry.full.profiled
  have hCE : carry (columnSum e ell) ell = 0 :=
    (hProfiled.run.literal_carries t ell 3 d e).1
  have hCa : carry a ell = 0 :=
    (hCarryMap ell (Nat.le_refl ell)).trans hCE
  have hNextMap : ∀ i, i < ell →
      nextColumns a ell i = nextColumns (columnSum e ell) ell i := by
    intro i hi
    have hReflectedIndex : ell - 1 - i < ell := by omega
    simp only [nextColumns, hCa, hCE, if_true]
    change output a i + output a (ell - 1 - i) =
      output (columnSum e ell) i + output (columnSum e ell) (ell - 1 - i)
    rw [output_congr_upto a (columnSum e ell) ell hEMap i hi,
      output_congr_upto a (columnSum e ell) ell hEMap
        (ell - 1 - i) hReflectedIndex]
  have hQCarryMap := carry_congr_upto
    (nextColumns a ell) (nextColumns (columnSum e ell) ell) ell hNextMap
  have hProfile4 := hProfiled.three (by rfl) 4 (by omega)
  have hIndex4 : ell - 1 - 4 = ell - 5 := by omega
  have hGuardE : DoubleLowGuard (columnSum e ell 4)
      (carry (columnSum e ell) 4 + carry (columnSum e ell) (ell - 5))
      (carry (nextColumns (columnSum e ell) ell) 4 +
        carry (nextColumns (columnSum e ell) ell) (ell - 5)) := by
    simpa only [hIndex4] using hProfile4.1
  have hGuardA : DoubleLowGuard (a 4)
      (carry a 4 + carry a (ell - 5))
      (carry (nextColumns a ell) 4 + carry (nextColumns a ell) (ell - 5)) := by
    rw [hEMap 4 (by omega), hCarryMap 4 (by omega),
      hCarryMap (ell - 5) (by omega), hQCarryMap 4 (by omega),
      hQCarryMap (ell - 5) (by omega)]
    exact hGuardE
  have hGuard : DoubleLowGuard (nextColumns (Q u L) L 4)
      (carry (nextColumns (Q u L) L) 4 +
        carry (nextColumns (Q u L) L) ((L + 1) - 5))
      (carry (nextColumns (nextColumns (Q u L) L) (L + 1)) 4 +
        carry (nextColumns (nextColumns (Q u L) L) (L + 1)) ((L + 1) - 5)) := by
    simpa only [a, hWidthE] using hGuardA
  have hTen : SeventeenTenProfiles u L :=
    growing_seventeen_fourth_profiles u (T u L) (R u L) L
      hu hT hR (by omega) hcU hcT hcR rfl rfl hLow hReflected
      hGrowG hPrefixG hGuard
  exact ⟨q, hdEq, hLEq, hrEq, hCorrelations, hSevenEight, hTen, hEMap⟩

#print axioms global_not_nine_fifteen_seventeen_ten_profiles
end Direct196Nongrowth.K3NotNineFifteenSeventeenTenProfiles
