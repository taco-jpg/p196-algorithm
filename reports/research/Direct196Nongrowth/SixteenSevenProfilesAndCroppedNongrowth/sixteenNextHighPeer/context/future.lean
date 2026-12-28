import P196.Direct196Nongrowth.K3NotNineFifteenIncomingLower
import P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix
import P196.Direct196Nongrowth.NongrowingTwoFourNinePorts

/-! SOURCE_ONLY_UNCOMPILED. This extends the SAME selected original history.
The entire incoming-nine parent conditional remains a literal conjunct.
No selected seed, extra future guard or independently chosen history occurs. -/
namespace Direct196Nongrowth.K3NotNineFifteenElevenFuture
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineFifteenFourthProfiles
open Direct196Nongrowth.K3NotNineFifteenIncomingLower
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def ElevenFuture (u : Nat → Nat) (L : Nat) (e : Nat → Nat) (ell : Nat) : Prop :=
  columnSum e ell 0 = 2 ∧ columnSum e ell 1 = 4 ∧ columnSum e ell 2 = 9 ∧
  columnSum e ell 3 + 2 = Q u L 3 ∧
  carry (columnSum e ell) 3 = 0 ∧
  carry (nextColumns (columnSum e ell) ell) 3 = 0 ∧
  nextColumns (columnSum e ell) ell 1 = 9 ∧
  nextColumns (columnSum e ell) ell 2 = 9 ∧
  carry (columnSum e ell) (ell - 3) = 1 ∧
  carry (nextColumns (columnSum e ell) ell) (ell - 3) = 1 ∧
  14 ≤ columnSum e ell 3 ∧ 16 ≤ Q u L 3 ∧
  carry (T u L) 4 = 0 ∧
  ((carry u (L - 4) = 0 ∧ carry (T u L) (L - 4) = 1 ∧
    T u L 3 = 3 ∧ R u L 3 = 8 ∧ Q u L 3 = 16 + carry (R u L) (L - 4)) ∨
   (carry u (L - 4) = 1 ∧ carry (T u L) (L - 4) = 0 ∧
    carry (R u L) (L - 4) = 0 ∧
    T u L 3 = 4 ∧ R u L 3 = 9 ∧ Q u L 3 = 18))

theorem global_not_nine_fifteen_eleven_future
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
        columnSum p L 3 = 11 → ElevenFuture (columnSum p L) L e ell) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_uniform_exit t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, hBranch, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen hThird
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  rcases hHistory with ⟨hp, hL, hWidth, hMap, _, _, _, hTail⟩
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hContinuation : FifteenContinuation u L := hOld.1.1.1.1.1.1.1
  have hPrefix : ThreeZeroPrefix u L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  have hRow : carry (T u L) 4 = 0 ∧
      T u L 3 = 3 + carry u (L - 4) ∧
      R u L 3 = 7 + 2 * carry u (L - 4) + carry (T u L) (L - 4) ∧
      Q u L 3 = 14 + 4 * carry u (L - 4) +
        2 * carry (T u L) (L - 4) + carry (R u L) (L - 4) ∧
      (carry u (L - 4) = 1 →
        carry (T u L) (L - 4) = 0 ∧ carry (R u L) (L - 4) = 0) := by
    rcases hContinuation.2.2.1 with hA | hB | hC | hD
    · have hx := hA.1
      omega
    · have hx := hB.1
      omega
    · exact hC.2
    · have hx := hD.1
      omega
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
  have hQHigh : 14 ≤ Q u L 3 := by
    have hw := hRow.2.2.2.1
    omega
  rcases hK3 with ⟨_, _, hg, hgrow, _, hfull, _⟩
  have hAdmG :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) g W hg
  have hG2 : columnSum g W 2 = 7 := (hQMap 2 (by omega)).symm.trans hQ2
  have hGHigh : 10 ≤ columnSum g W 3 := by
    have hm := hQMap 3 (by omega)
    omega
  have hEmit :=
    P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix.growing_eleven_two_seven_high_prefix
      (columnSum g W) W hAdmG (by omega) hgrow
      ⟨hEleven, hTwo, hG2⟩ hGHigh
  have hIncomingWidth := hfull.previous.original.entry.incoming_width
  have hIncoming0 := hfull.previous.original.entry.incoming_columns 0 (by omega)
  have hIncoming1 := hfull.previous.original.entry.incoming_columns 1 (by omega)
  have hIncoming2 := hfull.previous.original.entry.incoming_columns 2 (by omega)
  have hIncoming3 := hfull.previous.original.entry.incoming_columns 3 (by omega)
  have hE0 : columnSum e ell 0 = 2 := hIncoming0.symm.trans hEmit.1
  have hE1 : columnSum e ell 1 = 4 := hIncoming1.symm.trans hEmit.2.1
  have hE2 : columnSum e ell 2 = 9 := hIncoming2.symm.trans hEmit.2.2.1
  have hE3 : columnSum e ell 3 + 2 = Q u L 3 := by
    have heq := hEmit.2.2.2
    rw [hIncoming3] at heq
    exact heq.trans (hQMap 3 (by omega)).symm
  have hProfiled := hfull.previous.original.entry.full.profiled
  have hRun := hProfiled.run
  have hAdmE :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 3 + 1)) e ell hRun.start
  have hCE : carry (columnSum e ell) ell = 0 :=
    (hRun.literal_carries t ell 3 d e).1
  have hProfile2 := hProfiled.three (by rfl) 2 (by omega)
  have hIndex2 : ell - 1 - 2 = ell - 3 := by omega
  have hGuard : DoubleLowGuard 9
      (carry (columnSum e ell) 2 + carry (columnSum e ell) (ell - 3))
      (carry (nextColumns (columnSum e ell) ell) 2 +
        carry (nextColumns (columnSum e ell) ell) (ell - 3)) := by
    simpa only [hE2, hIndex2] using hProfile2.1
  have hFuture :=
    P196.Direct196Nongrowth.NongrowingTwoFourNinePorts.nongrowing_two_four_nine_ports
      (columnSum e ell) ell hAdmE (by omega) hCE ⟨hE0, hE1, hE2⟩ hGuard
  have hEHigh : 14 ≤ columnSum e ell 3 := by
    rcases hFuture.2.2.2.2.2.2 with hNine | hHigh
    · omega
    · exact hHigh
  have hNewHigh : 16 ≤ Q u L 3 := by omega
  have hAdmT : Admissible L (T u L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hAdmR : Admissible L (R u L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T u L) L hAdmT
  have hUBack := carry_bounded u L hu.2.2.1 (L - 4) (Nat.sub_le _ _)
  have hTBack := carry_bounded (T u L) L hAdmT.2.2.1 (L - 4) (Nat.sub_le _ _)
  have hRBack := carry_bounded (R u L) L hAdmR.2.2.1 (L - 4) (Nat.sub_le _ _)
  refine ⟨hE0, hE1, hE2, hE3, hFuture.1, hFuture.2.1, hFuture.2.2.1,
    hFuture.2.2.2.1, hFuture.2.2.2.2.1, hFuture.2.2.2.2.2.1,
    hEHigh, hNewHigh, hRow.1, ?_⟩
  by_cases hZero : carry u (L - 4) = 0
  · have hOne : carry (T u L) (L - 4) = 1 := by
      have hw := hRow.2.2.2.1
      omega
    exact Or.inl ⟨hZero, hOne, by have hy := hRow.2.1; omega,
      by have hz := hRow.2.2.1; omega, by have hw := hRow.2.2.2.1; omega⟩
  · have hOne : carry u (L - 4) = 1 := by omega
    have hZeros := hRow.2.2.2.2 hOne
    exact Or.inr ⟨hOne, hZeros.1, hZeros.2, by have hy := hRow.2.1; omega,
      by have hz := hRow.2.2.1; omega, by have hw := hRow.2.2.2.1; omega⟩

#print axioms global_not_nine_fifteen_eleven_future
end Direct196Nongrowth.K3NotNineFifteenElevenFuture
