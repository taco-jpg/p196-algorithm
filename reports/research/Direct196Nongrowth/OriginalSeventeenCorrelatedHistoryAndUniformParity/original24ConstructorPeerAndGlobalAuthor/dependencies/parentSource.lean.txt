import P196.Direct196Nongrowth.K3NotNineFifteenElevenFourth
import P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction

/-! SOURCE_ONLY_UNCOMPILED.
The full original eight-premise conclusion and its SAME p,L witnesses remain.
The actual future guard is transported only inside the canonical width.
No equality of total column functions or new selection premise is assumed. -/
namespace Direct196Nongrowth.K3NotNineFifteenSeventeenNextNonNine
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineFifteenFourthProfiles
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
open Direct196Nongrowth.K3NotNineFifteenElevenFuture
open Direct196Nongrowth.K3NotNineFifteenElevenFourth
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem global_not_nine_fifteen_seventeen_next_ne_nine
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
        Q (columnSum p L) L 3 = 17 → Q (columnSum p L) L 4 ≠ 9) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch⟩ :=
    global_not_nine_fifteen_eleven_fourth t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, hFourthBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hSeventeen hNine
  rcases hHistory with ⟨hp, hL, hWidth, hMap, _, _, _, hTail⟩
  let u := columnSum p L
  have hPrefix : ThreeZeroPrefix u L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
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
  have hG2 : columnSum g W 2 = 7 := (hQMap 2 (by omega)).symm.trans hQ2
  have hG17 : columnSum g W 3 = 17 :=
    (hQMap 3 (by omega)).symm.trans hSeventeen
  have hG9 : columnSum g W 4 = 9 :=
    (hQMap 4 (by omega)).symm.trans hNine
  rcases hK3 with ⟨_, _, hg, hgrow, _, hfull, _⟩
  have hAdmG :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) g W hg
  have hIncomingWidth := hfull.previous.original.entry.incoming_width
  let a := nextColumns (columnSum g W) W
  have hEMap : ∀ i, i < ell → a i = columnSum e ell i := by
    intro i hi
    exact hfull.previous.original.entry.incoming_columns i hi
  have hCarryMap := carry_congr_upto a (columnSum e ell) ell hEMap
  have hProfiled := hfull.previous.original.entry.full.profiled
  have hCE : carry (columnSum e ell) ell = 0 :=
    (hProfiled.run.literal_carries t ell 3 d e).1
  have hCa : carry a ell = 0 :=
    (hCarryMap ell (Nat.le_refl ell)).trans hCE
  have hNextMap : ∀ i, i < ell →
      nextColumns a ell i = nextColumns (columnSum e ell) ell i := by
    intro i hi
    have hReflected : ell - 1 - i < ell := by omega
    simp only [nextColumns, hCa, hCE, if_true]
    change output a i + output a (ell - 1 - i) =
      output (columnSum e ell) i + output (columnSum e ell) (ell - 1 - i)
    rw [output_congr_upto a (columnSum e ell) ell hEMap i hi,
      output_congr_upto a (columnSum e ell) ell hEMap (ell - 1 - i) hReflected]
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
  have hGuard : DoubleLowGuard (nextColumns (columnSum g W) W 4)
      (carry (nextColumns (columnSum g W) W) 4 +
        carry (nextColumns (columnSum g W) W) ((W + 1) - 5))
      (carry (nextColumns (nextColumns (columnSum g W) W) (W + 1)) 4 +
        carry (nextColumns (nextColumns (columnSum g W) W) (W + 1)) ((W + 1) - 5)) := by
    simpa only [a, hIncomingWidth] using hGuardA
  exact P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction.growing_seventeen_nine_future_guard_impossible
    (columnSum g W) W hAdmG (by omega) hgrow
    ⟨hEleven, hTwo, hG2⟩ hG17 hG9 hGuard

#print axioms global_not_nine_fifteen_seventeen_next_ne_nine
end Direct196Nongrowth.K3NotNineFifteenSeventeenNextNonNine
