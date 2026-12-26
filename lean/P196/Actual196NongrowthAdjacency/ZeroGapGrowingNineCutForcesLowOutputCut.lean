import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
The full physical growing v-to-q join prevents a second high carry from
surviving behind an actual nine boundary with low-v carry0 and high-v carry1.
The finite induction reaches the actual terminal carry.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem growing_nine_fifth_cut_forces_low_output_cut
    (v q : Nat → Nat) (V Q : Nat)
    (hv : Admissible V v) (hq : Admissible Q q)
    (hvG : carry v V = 1) (hWidth : V+1 = Q)
    (hvq : ∀ i, i < Q → nextColumns v V i = q i)
    (hV : 5 ≤ V)
    (hv4 : v 4 = 9)
    (hLow5 : carry v 5 = 0)
    (hHigh5 : carry v (V-5) = 1) :
    carry q (Q-5) = 0 := by
  have hqBit := carry_bounded q Q hq.2.2.1 (Q-5) (Nat.sub_le Q 5)
  by_cases hqZero : carry q (Q-5) = 0
  · exact hqZero
  · exfalso
    have hqOne : carry q (Q-5) = 1 := by omega
    have hstep :
        ∀ i, 5 ≤ i → i < V →
          v (i-1) = 9 →
          carry v i = 0 →
          carry v (V-i) = 1 →
          carry q (Q-i) = 1 →
          v i = 9 ∧
          carry v (i+1) = 0 ∧
          carry v (V-(i+1)) = 1 ∧
          carry q (Q-(i+1)) = 1 := by
      intro i hi5 hiV hPrevious hLow hHigh hQHigh
      have hiQ : i < Q := by omega
      have hiPrevious : i-1 < V := by omega
      have hPreviousNext : i-1+1 = i := by omega
      have hPreviousReflect : V-1-(i-1) = V-i := by omega
      have hDelay : extended v V (V-i) = 0 := by
        have h := folded_delay_update v V (i-1) hiPrevious hv.2.2.2.1
        rw [hPreviousNext, hPreviousReflect, hPrevious, hHigh] at h
        exact h
      have hEmission : q i = v i % 10 := by
        have h := folded_emission_overflow v V i hiV hvG
        have hj := hvq i hiQ
        simpa only [hLow, hDelay, Nat.add_zero] using hj.symm.trans h
      have hqSmall : q i ≤ 9 := by
        have hmod := Nat.mod_lt (v i) (by decide : 0 < 10)
        omega
      have hQReflect : Q-1-i = Q-(i+1) := by omega
      have hqUpper := (folded_carry_transition q Q i hiQ hq.2.2.2.1).2
      rw [hQHigh, hQReflect] at hqUpper
      have hqNextBound := carry_bounded q Q hq.2.2.1
        (Q-(i+1)) (Nat.sub_le Q (i+1))
      have hqNine : q i = 9 := by omega
      have hqNextHigh : carry q (Q-(i+1)) = 1 := by omega
      have hvBound := hv.2.2.1 i hiV
      have hvNine : v i = 9 := by omega
      have hvLower := (folded_carry_transition v V i hiV hv.2.2.2.1).1
      rw [hvNine, hLow] at hvLower
      have hvNextLow : carry v (i+1) = 0 := by omega
      have hVReflect : V-1-i = V-(i+1) := by omega
      have hvUpper := (folded_carry_transition v V i hiV hv.2.2.2.1).2
      rw [hHigh, hvNine, hVReflect] at hvUpper
      have hvNextBound := carry_bounded v V hv.2.2.1
        (V-(i+1)) (Nat.sub_le V (i+1))
      have hvNextHigh : carry v (V-(i+1)) = 1 := by omega
      exact ⟨hvNine, hvNextLow, hvNextHigh, hqNextHigh⟩
    have hprop : ∀ j, 5+j ≤ V →
        v (5+j-1) = 9 ∧
        carry v (5+j) = 0 ∧
        carry v (V-(5+j)) = 1 ∧
        carry q (Q-(5+j)) = 1 := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨hv4, hLow5, hHigh5, hqOne⟩
      | succ j ih =>
        intro hj
        obtain ⟨hPrevious, hLow, hHigh, hQHigh⟩ := ih (by omega)
        have hNext := hstep (5+j) (by omega) (by omega)
          hPrevious hLow hHigh hQHigh
        have hIndex : 5+(j+1) = (5+j)+1 := by omega
        change v (5+(j+1)-1) = 9 ∧
          carry v (5+(j+1)) = 0 ∧
          carry v (V-(5+(j+1))) = 1 ∧
          carry q (Q-(5+(j+1))) = 1
        rw [hIndex, Nat.add_sub_cancel]
        exact hNext
    have hFinal := hprop (V-5) (by omega)
    have hEndIndex : 5+(V-5) = V := by omega
    rw [hEndIndex] at hFinal
    have hTerminalZero : carry v V = 0 := hFinal.2.1
    omega

#print axioms growing_nine_fifth_cut_forces_low_output_cut

end P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut
