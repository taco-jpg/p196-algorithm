import P196.Direct196Nongrowth.K3NotNineFifteenElevenFuture
import P196.Direct196Nongrowth.NongrowingOneZeroReflectedBounds

/-! SOURCE_ONLY_UNCOMPILED.
The SAME original eight-premise history and whole future-profile result
are retained. All fifteen local arguments are supplied at index4.
No incoming upper-bound hypothesis is used. -/
namespace Direct196Nongrowth.K3NotNineFifteenElevenFourth
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineFifteenFourthProfiles
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
open Direct196Nongrowth.K3NotNineFifteenElevenFuture
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def ElevenFourth (u : Nat → Nat) (L : Nat) : Prop :=
  4 ≤ u 4 ∧ u 4 ≤ 11 ∧
    ((carry u (L - 4) = 0 ∧ carry (T u L) (L - 4) = 1 ∧
        u 4 ≤ 9 ∧ 9 ≤ (T u L) 4 ∧
        (T u L) 4 + 10 * carry u (4 + 1) =
          2 * u 4 + 1 + carry u (L - (4 + 1)) ∧
        (R u L) 4 + 10 * (carry (T u L) (4 + 1) + 1) =
          2 * (T u L) 4 + carry (T u L) (L - (4 + 1)) ∧
        (u 4 = 9 →
          carry u (L - (4 + 1)) = 0 ∧ carry u (4 + 1) = 1 ∧
          (T u L) 4 = 9 ∧ carry (T u L) (L - (4 + 1)) = 1 ∧ carry (T u L) (4 + 1) = 0 ∧
          (R u L) 4 = 9 ∧ carry (R u L) (4 + 1) = 0 ∧
          carry (R u L) (L - 4) = carry (R u L) (L - (4 + 1)))) ∨
      (carry u (L - 4) = 1 ∧ carry (T u L) (L - 4) = 0 ∧ carry (R u L) (L - 4) = 0 ∧
        9 ≤ u 4 ∧ (T u L) 4 ≤ 4 ∧ (R u L) 4 ≤ 9 ∧
        carry u (4 + 1) = 1 ∧ carry (T u L) (4 + 1) = 0 ∧ carry (R u L) (4 + 1) = 0 ∧
        (T u L) 4 + 20 = 2 * u 4 + 1 + carry u (L - (4 + 1)) ∧
        (R u L) 4 = 2 * (T u L) 4 + carry (T u L) (L - (4 + 1)) ∧
        (R u L) 4 + carry (R u L) (L - (4 + 1)) ≤ 9))

theorem global_not_nine_fifteen_eleven_fourth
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
        columnSum p L 3 = 11 → ElevenFourth (columnSum p L) L) := by
  obtain ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch⟩ :=
    global_not_nine_fifteen_eleven_future t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird
  have hOld := hOldBranch hEleven hcU hcT hcR hTwo hFifteen
  have hFuture := hFutureBranch hEleven hcU hcT hcR hTwo hFifteen hThird
  rcases hHistory with ⟨hp, hL, _, _, _, _, _, _⟩
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hContinuation : FifteenContinuation u L := hOld.1.1.1.1.1.1.1
  have hT : Admissible L (T u L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  rcases hFuture with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTLow, hCases⟩
  have hLow : carry u 4 = 1 ∧ carry (T u L) 4 = 0 ∧ carry (R u L) 4 = 0 :=
    ⟨hContinuation.1, hTLow, hContinuation.2.1⟩
  have hReflected :
      (carry u (L - 4) = 0 ∧ carry (T u L) (L - 4) = 1) ∨
      (carry u (L - 4) = 1 ∧ carry (T u L) (L - 4) = 0 ∧
        carry (R u L) (L - 4) = 0) := by
    rcases hCases with hA | hB
    · exact Or.inl ⟨hA.1, hA.2.1⟩
    · exact Or.inr ⟨hB.1, hB.2.1, hB.2.2.1⟩
  exact P196.Direct196Nongrowth.NongrowingOneZeroReflectedBounds.nongrowing_one_zero_reflected_bounds
    u (T u L) (R u L) L 4 hu hT hR (by omega) hcU hcT rfl rfl hLow hReflected

#print axioms global_not_nine_fifteen_eleven_fourth
end Direct196Nongrowth.K3NotNineFifteenElevenFourth
