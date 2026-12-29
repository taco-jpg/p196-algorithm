import P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing

/-! SOURCE_ONLY_UNCOMPILED.
The surviving epsilon-zero F5=8 branch fixes the SAME G fifth/sixth ports.
The gamma bit is unrestricted. -/
namespace P196.Direct196Nongrowth.Earlier000ZeroEpsilonEightSixth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

private theorem eight_sixth_core (g delta b s : Nat)
    (hg : g ≤ 18) (hd : delta ≤ 1) (hb : b ≤ 1)
    (hz : delta = 0 → b = 0)
    (hBack : b = (g + s) / 10)
    (hEmit : 8 = (g + delta) % 10 + (9 + 9 * delta + b) % 10) :
    delta = 1 ∧ b = 0 ∧ g = 9 ∧ s = 0 := by
  have hdOne : delta = 1 := by
    rcases bit_cases delta hd with hZero | hOne
    · have hbZero := hz hZero
      simp only [hZero, hbZero, Nat.mul_zero, Nat.add_zero, Nat.reduceMod] at hEmit
      omega
    · exact hOne
  have hbZero : b = 0 := by
    rcases bit_cases b hb with hZero | hOne
    · exact hZero
    · simp only [hdOne, hOne, Nat.mul_one, Nat.reduceAdd, Nat.reduceMod] at hEmit
      omega
  have hResidue : (g + 1) % 10 = 0 := by
    simp only [hdOne, hbZero, Nat.mul_one, Nat.add_zero,
      Nat.reduceAdd, Nat.reduceMod] at hEmit
    omega
  have hQuotientBound : (g + 1) / 10 ≤ 1 := by omega
  have hDivision := Nat.mod_add_div (g + 1) 10
  have hgNine : g = 9 := by omega
  have hsZero : s = 0 := by omega
  exact ⟨hdOne, hbZero, hgNine, hsZero⟩

/-- The exact F5=8 emission fixes delta and both actual reflected G carries. -/
theorem zero_epsilon_eight_scalars (g delta b s : Nat)
    (hg : g ≤ 18) (hd : delta ≤ 1) (hb : b ≤ 1)
    (hz : delta = 0 → b = 0)
    (hBack : b = (g + s) / 10)
    (hEmit : 8 = (g + delta) % 10 + (9 + 9 * delta + b) % 10) :
    delta = 1 ∧ b = 0 ∧ g = 9 ∧ s = 0 := by
  exact eight_sixth_core g delta b s hg hd hb hz hBack hEmit

private theorem active_sixth (L i : Nat) (hL : 6 ≤ L) (hi : i ≤ 5) :
    i < L := by omega

/-- Retain the entire raw epsilon-zero profile and attach the SAME G ports. -/
theorem physical_zero_epsilon_eight_ports
    (g : Nat → Nat) (J : Nat) (hg : Admissible J g) (hJ : 6 ≤ J)
    (hGrow : carry g J = 1)
    (hRaw : SixNineZeroThetaGrowingPorts g J 0)
    (hOut : nextColumns g J 5 = 8) :
    SixNineZeroThetaGrowingPorts g J 0 ∧
    carry g (J - 4) = 1 ∧ g 4 = 18 ∧ carry g 5 = 1 ∧
    g 5 = 9 ∧ carry g (J - 5) = 0 ∧ carry g (J - 6) = 0 ∧ carry g 6 = 1 := by
  have hKeep := hRaw
  rcases hRaw.2.2.2.2 with hZero | hWrong
  · obtain ⟨_hEps, _hG2, _hL3, _hCmp2, _hG3, _hL4,
      hG4, hL5, _hCmp3, hDeltaZero⟩ := hZero
    have hJ4 := active_sixth J 4 hJ (by decide)
    have hJ5 := active_sixth J 5 hJ (by decide)
    have hDelta := carry_bounded g J hg.2.2.1 (J - 4) (Nat.sub_le J 4)
    have hBackBound := carry_bounded g J hg.2.2.1 (J - 5) (Nat.sub_le J 5)
    have hBack : carry g (J - 5) = (g 5 + carry g (J - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition g J 5 hJ5 hg.2.2.2.1).2
    have hDelay : extended g J (J - 5) =
        (9 + 9 * carry g (J - 4) + carry g (J - 5)) % 10 := by
      simpa only [hG4, Nat.sub_sub, Nat.reduceAdd] using
        folded_delay_update g J 4 hJ4 hg.2.2.2.1
    have hEmit : 8 = (g 5 + carry g (J - 4)) % 10 +
        (9 + 9 * carry g (J - 4) + carry g (J - 5)) % 10 := by
      simpa only [hOut, hL5, hDelay] using
        folded_emission_overflow g J 5 hJ5 hGrow
    obtain ⟨hD1, hB0, hG9, hS0⟩ := zero_epsilon_eight_scalars
      (g 5) (carry g (J - 4)) (carry g (J - 5)) (carry g (J - 6))
      (hg.2.2.1 5 hJ5) hDelta hBackBound hDeltaZero hBack hEmit
    have hFourth : g 4 = 18 := by
      simpa only [hD1, Nat.mul_one, Nat.reduceAdd] using hG4
    have hLow5 : carry g 5 = 1 := hL5.trans hD1
    have hLow6 : carry g 6 = 1 := by
      change (g 5 + carry g 5) / 10 = 1
      rw [hG9, hLow5]
    exact ⟨hKeep, hD1, hFourth, hLow5, hG9, hB0, hS0, hLow6⟩
  · have hImpossible := hWrong.1
    omega

#print axioms zero_epsilon_eight_scalars
#print axioms physical_zero_epsilon_eight_ports
end P196.Direct196Nongrowth.Earlier000ZeroEpsilonEightSixth
