import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
This finite mirror-port supplier uses the SAME growing v-to-q join.
A zero reflected q carry propagates a tail of actual nine columns.
Its final column contradicts the actual symmetric outer pair v0!=9.
The induction structure is adapted from the accepted opposite-port
growing_nine_fifth_cut_forces_low_output_cut supplier; that theorem's
low0/high1 hypotheses and terminal-carry argument do not apply here.
No infinite-row or realizability premise is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

theorem growing_nine_mirror_boundary_forces_high_output_cut
    (v q : Nat → Nat) (V Q s : Nat)
    (hv : Admissible V v) (hq : Admissible Q q)
    (hvG : carry v V = 1) (hWidth : V+1 = Q)
    (hvq : ∀ i, i < Q → nextColumns v V i = q i)
    (hs : 1 ≤ s) (hsV : s ≤ V)
    (hHead : v 0 ≠ 9)
    (hPrevious : v (s-1) = 9)
    (hLow : carry v s = 1)
    (hHigh : carry v (V-s) = 0) :
    carry q (Q-s) = 1 := by
  have hqBit := carry_bounded q Q hq.2.2.1 (Q-s) (Nat.sub_le Q s)
  by_cases hqOne : carry q (Q-s) = 1
  · exact hqOne
  · exfalso
    have hqZero : carry q (Q-s) = 0 := by omega
    have hstep :
        ∀ i, s ≤ i → i < V →
          v (i-1) = 9 →
          carry v i = 1 →
          carry v (V-i) = 0 →
          carry q (Q-i) = 0 →
          v i = 9 ∧
          carry v (i+1) = 1 ∧
          carry v (V-(i+1)) = 0 ∧
          carry q (Q-(i+1)) = 0 := by
      intro i hiS hiV hPrevious hLow hHigh hQHigh
      have hiQ : i < Q := by omega
      have hiPrevious : i-1 < V := by omega
      have hPreviousNext : i-1+1 = i := by omega
      have hPreviousReflect : V-1-(i-1) = V-i := by omega
      have hDelay : extended v V (V-i) = 9 := by
        have h := folded_delay_update v V (i-1) hiPrevious hv.2.2.2.1
        rw [hPreviousNext, hPreviousReflect, hPrevious, hHigh] at h
        exact h
      have hEmission : q i = (v i + 1) % 10 + 9 := by
        have h := folded_emission_overflow v V i hiV hvG
        have hj := hvq i hiQ
        simpa only [hLow, hDelay] using hj.symm.trans h
      have hQReflect : Q-1-i = Q-(i+1) := by omega
      have hqUpper := (folded_carry_transition q Q i hiQ hq.2.2.2.1).2
      rw [hQHigh, hQReflect] at hqUpper
      have hqNextBound := carry_bounded q Q hq.2.2.1
        (Q-(i+1)) (Nat.sub_le Q (i+1))
      have hqNine : q i = 9 := by omega
      have hqNextHigh : carry q (Q-(i+1)) = 0 := by omega
      have hvBound := hv.2.2.1 i hiV
      have hvNine : v i = 9 := by omega
      have hvLower := (folded_carry_transition v V i hiV hv.2.2.2.1).1
      rw [hvNine, hLow] at hvLower
      have hvNextLow : carry v (i+1) = 1 := by omega
      have hVReflect : V-1-i = V-(i+1) := by omega
      have hvUpper := (folded_carry_transition v V i hiV hv.2.2.2.1).2
      rw [hHigh, hvNine, hVReflect] at hvUpper
      have hvNextBound := carry_bounded v V hv.2.2.1
        (V-(i+1)) (Nat.sub_le V (i+1))
      have hvNextHigh : carry v (V-(i+1)) = 0 := by omega
      exact ⟨hvNine, hvNextLow, hvNextHigh, hqNextHigh⟩
    have hprop : ∀ j, s+j ≤ V →
        v (s+j-1) = 9 ∧
        carry v (s+j) = 1 ∧
        carry v (V-(s+j)) = 0 ∧
        carry q (Q-(s+j)) = 0 := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨hPrevious, hLow, hHigh, hqZero⟩
      | succ j ih =>
        intro hj
        obtain ⟨hPrevious, hLow, hHigh, hQHigh⟩ := ih (by omega)
        have hNext := hstep (s+j) (by omega) (by omega)
          hPrevious hLow hHigh hQHigh
        have hIndex : s+(j+1) = (s+j)+1 := by omega
        change v (s+(j+1)-1) = 9 ∧
          carry v (s+(j+1)) = 1 ∧
          carry v (V-(s+(j+1))) = 0 ∧
          carry q (Q-(s+(j+1))) = 0
        rw [hIndex, Nat.add_sub_cancel]
        exact hNext
    have hFinal := hprop (V-s) (by omega)
    have hEndIndex : s+(V-s) = V := by omega
    rw [hEndIndex] at hFinal
    have hLast : v (V-1) = 9 := hFinal.1
    have hVPositive : 0 < V := by omega
    have hSymmetric : v 0 = v (V-1) := by
      simpa only [Nat.sub_zero] using hv.2.2.2.1 0 hVPositive
    exact hHead (hSymmetric.trans hLast)

#print axioms growing_nine_mirror_boundary_forces_high_output_cut

end P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut
