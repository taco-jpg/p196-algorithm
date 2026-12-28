import P196.Direct196Nongrowth.Original24SevenEightOlderCarry
import P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing

/-! SOURCE_ONLY_UNCOMPILED.
Retain the whole prior Original24 result. Derive all three actual growing
maps and normalized widths from its SAME supplied rows; no caller supplies
an extra fifth coefficient, reflected bit, row, guard or room premise.
The private canonical map helper is literal from recovered FifthHistory. -/
namespace P196.Direct196Nongrowth.Original24SevenEightFollowingTransport
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open Audit295.Original24GlobalInterface
open P196.Direct196Nongrowth.Original24SevenEightCorrelations
open P196.Direct196Nongrowth.Original24SevenEightOlderCarry
open P196.Direct196Nongrowth.ThreeGrowingSevenEightFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

theorem original24_seven_eight_following_transport
    (tau : Nat) (q : Original24Inputs tau) (hLower : 7 ≤ q.r) :
    ((CorrelatedOriginal24History q ∧ SevenEightCorrelation q) ∧
    (columnSum q.f q.U 4 = 9 →
      carry (columnSum q.f q.U) 4 = 0 ∧
      carry (columnSum q.f q.U) 5 = 0 ∧
      carry (columnSum q.f q.U) (q.U - 3) = 0 ∧
      carry (columnSum q.f q.U) (q.U - 4) = q.r - 7 ∧
      carry (columnSum q.f q.U) (q.U - 5) = q.r - 7)) ∧
    FollowingTransport (columnSum q.f q.U) (columnSum q.a q.V)
      (columnSum q.e q.W) (columnSum q.d q.L) q.U q.r := by
  have hParent := original24_seven_eight_older_following_carry tau q hLower
  have hHistory : CorrelatedOriginal24History q := hParent.1.1
  have hCorrelation : SevenEightCorrelation q := hParent.1.2
  have hFifth := hHistory.1.1.1
  rcases hFifth with ⟨hV5, hW6, hWV, hLW, hIncoming, hEWord,
    hAGrow0, _hELow5, _hEBack4, _hAAlternatives⟩
  have hAWord : wordPrefix (columnSum q.a q.V) 5 = [9,16,11,9,q.r+7] :=
    hHistory.1.1.2.1
  have hRoom : 6 ≤ q.U := hHistory.1.1.2.2.1
  have hFGrow : carry (columnSum q.f q.U) q.U = 1 :=
    hHistory.1.1.2.2.2.2.1
  have hVU : q.V = q.U + 1 := hHistory.1.1.2.2.2.2.2.1
  have hWU : q.W = q.U + 2 := by omega
  have hLU : q.L = q.U + 3 := by omega
  have hF3 : columnSum q.f q.U 3 = 5 := hHistory.2.2.2.1
  have hA4 : columnSum q.a q.V 4 = q.r + 7 := by
    have h := congrArg (fun w : List Nat => w.getD 4 0) hAWord
    change columnSum q.a q.V 4 = q.r + 7 at h
    exact h
  have hE4 : columnSum q.e q.W 4 = q.r - 2 := by
    have h := congrArg (fun w : List Nat => w.getD 4 0) hEWord
    change columnSum q.e q.W 4 = q.r - 2 at h
    exact h
  have hRead (F B C : List Nat)
      (h : (wordPrefix (columnSum q.f q.U) 5,
        wordPrefix (columnSum q.b q.B) 5, wordPrefix (columnSum q.c q.C) 5) =
        (F,B,C)) : columnSum q.f q.U 4 = F.getD 4 0 := by
    have h' := congrArg
      (fun p : List Nat × List Nat × List Nat => p.1.getD 4 0) h
    change columnSum q.f q.U 4 = F.getD 4 0 at h'
    exact h'
  have hPhase :
      (q.r = 7 ∧ columnSum q.f q.U 4 = 9) ∨
      (q.r = 8 ∧ columnSum q.f q.U 4 = 9) ∨
      (q.r = 7 ∧ columnSum q.f q.U 4 = 18) := by
    rcases hCorrelation with ⟨hSeven, hRows⟩ | ⟨hEight, hRows⟩
    · simp only [sevenRows, List.mem_cons, List.mem_singleton] at hRows
      rcases hRows with h | h | h
      · exact Or.inl ⟨hSeven, hRead _ _ _ h⟩
      · exact Or.inl ⟨hSeven, hRead _ _ _ h⟩
      · exact Or.inr (Or.inr ⟨hSeven, hRead _ _ _ h⟩)
    · simp only [eightRows, List.mem_cons, List.mem_singleton] at hRows
      rcases hRows with h | h
      · exact Or.inr (Or.inl ⟨hEight, hRead _ _ _ h⟩)
      · exact Or.inr (Or.inl ⟨hEight, hRead _ _ _ h⟩)
  have hTime : 3 ≤ tau := by
    by_cases ht : 3 ≤ tau
    · exact ht
    · have hIndices : tau - 3 = tau - 2 := by omega
      have hSameA : Canonical (orbit 196 (tau - 3)) q.a q.V := by
        rw [hIndices]
        exact q.ha
      have hEqual :=
        (DecimalPrefixObstruction.canonical_columns_agree
          (orbit 196 (tau - 3)) q.f q.a q.U q.V q.hf hSameA).1
      have hGrowthWidth : q.V = q.U + 1 := hHistory.1.1.2.2.2.2.2.1
      omega
  have hShiftF : tau - 3 + 1 = tau - 2 := by omega
  have hShiftA : tau - 2 + 1 = tau - 1 := by omega
  have hShiftE : tau - 1 + 1 = tau := by omega
  have hStepF : step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) := by
    change orbit 196 (tau - 3 + 1) = orbit 196 (tau - 2)
    rw [hShiftF]
  have hStepA : step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) := by
    change orbit 196 (tau - 2 + 1) = orbit 196 (tau - 1)
    rw [hShiftA]
  have hStepE : step (orbit 196 (tau - 1)) = orbit 196 tau := by
    change orbit 196 (tau - 1 + 1) = orbit 196 tau
    rw [hShiftE]
  have hCanA : Canonical (step (orbit 196 (tau - 3))) q.a q.V := by
    rw [hStepF]
    exact q.ha
  have hCanE : Canonical (step (orbit 196 (tau - 2))) q.e q.W := by
    rw [hStepA]
    exact q.he
  have hCanU : Canonical (step (orbit 196 (tau - 1))) q.d q.L := by
    rw [hStepE]
    exact q.hd
  have hFA := next_agrees (orbit 196 (tau - 3)) q.f q.a q.U q.V q.hf hCanA
  have hAE := next_agrees (orbit 196 (tau - 2)) q.a q.e q.V q.W q.ha hCanE
  have hEU := next_agrees (orbit 196 (tau - 1)) q.e q.d q.W q.L q.he hCanU
  have hf : Admissible q.U (columnSum q.f q.U) :=
    NormalizationBridge.canonical_admissible (orbit 196 (tau - 3)) q.f q.U q.hf
  have ha : Admissible (q.U + 1) (columnSum q.a q.V) := by
    rw [← hVU]
    exact NormalizationBridge.canonical_admissible (orbit 196 (tau - 2)) q.a q.V q.ha
  have he : Admissible (q.U + 2) (columnSum q.e q.W) := by
    rw [← hWU]
    exact NormalizationBridge.canonical_admissible (orbit 196 (tau - 1)) q.e q.W q.he
  have hu : Admissible (q.U + 3) (columnSum q.d q.L) := by
    rw [← hLU]
    exact NormalizationBridge.canonical_admissible (orbit 196 tau) q.d q.L q.hd
  have hAGrow : carry (columnSum q.a q.V) (q.U + 1) = 1 := by
    rw [← hVU]
    exact hAGrow0
  have hEGrow : carry (columnSum q.e q.W) (q.U + 2) = 1 := by
    rw [← hWU]
    have hBound := carry_bounded (columnSum q.e q.W) q.W
      (NormalizationBridge.canonical_admissible
        (orbit 196 (tau - 1)) q.e q.W q.he).2.2.1 q.W (by omega)
    by_cases hZero : carry (columnSum q.e q.W) q.W = 0
    · have hWidth := hEU.1
      simp only [nextWidth, hZero, if_true] at hWidth
      omega
    · omega
  have hFA4 : columnSum q.a q.V 4 = nextColumns (columnSum q.f q.U) q.U 4 :=
    (hFA.2 4 (by omega)).symm
  have hFA5 : columnSum q.a q.V 5 = nextColumns (columnSum q.f q.U) q.U 5 :=
    (hFA.2 5 (by omega)).symm
  have hAE5 : columnSum q.e q.W 5 =
      nextColumns (columnSum q.a q.V) (q.U + 1) 5 := by
    rw [← hVU]
    exact (hAE.2 5 (by omega)).symm
  have hEU5 : columnSum q.d q.L 5 =
      nextColumns (columnSum q.e q.W) (q.U + 2) 5 := by
    rw [← hWU]
    exact (hEU.2 5 (by omega)).symm
  have hNew := three_growing_seven_eight_following_transport
    (columnSum q.f q.U) (columnSum q.a q.V) (columnSum q.e q.W)
    (columnSum q.d q.L) q.U q.r hf ha he hu hRoom
    hFGrow hAGrow hEGrow hFA4 hFA5 hAE5 hEU5 hF3 hPhase hA4 hE4
  exact ⟨hParent, hNew⟩

#print axioms original24_seven_eight_following_transport
end P196.Direct196Nongrowth.Original24SevenEightFollowingTransport
