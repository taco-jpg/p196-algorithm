import P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
import P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The epsilon-zero sixth column uses only the selected raw growing ports.
No relation between the two earlier reflected bits is assumed.
All four supplied rows, widths, maps and carries remain the SAME.
-/
namespace P196.Direct196Nongrowth.Earlier000ZeroEpsilonSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
open P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

private theorem sixth_active (L i : Nat) (hL : 6 ≤ L) (hi : i ≤ 5) :
    i < L := by omega

private theorem later_widths (J M C : Nat)
    (hJ : 6 ≤ J) (hJM : J + 1 = M) (hMC : M + 1 = C) :
    6 ≤ M ∧ 6 ≤ C := by omega

private theorem zero_growing_fifth_ports (g : Nat → Nat) (J : Nat)
    (h : SixNineZeroThetaGrowingPorts g J 0) :
    g 4 = 9 + 9 * carry g (J - 4) ∧
    carry g 5 = carry g (J - 4) ∧
    (carry g (J - 4) = 0 → carry g (J - 5) = 0) := by
  rcases h.2.2.2.2 with hZero | hOne
  · obtain ⟨_hEpsilon, _h2, _hl3, _hOrder2, _h3, _hl4,
      h4, hl5, _hOrder4, hNext⟩ := hZero
    exact ⟨h4, hl5, hNext⟩
  · have hBad : (0 : Nat) = 1 := hOne.1
    omega

private theorem zero_epsilon_sixth_core
    (g f e delta r s : Nat)
    (hDelta : delta ≤ 1) (hR : r ≤ 1) (hS : s ≤ 1)
    (hNextZero : delta = 0 → r = 0)
    (hGrow : f = (g + delta) % 10 + (9 + 9 * delta + r) % 10)
    (hBack : 0 = (f + s) / 10)
    (hFlat : e = (f + 1) % 10 + (f + s) % 10) :
    (f = 8 ∨ f = 9) ∧
    ((f = 8 ∧ (e = 17 ∨ e = 18)) ∨
      (f = 9 ∧ s = 0 ∧ e = 9)) := by
  have hLower : 8 ≤ f := by
    rcases bit_cases delta hDelta with rfl | rfl
    · have hr : r = 0 := hNextZero rfl
      rw [hr] at hGrow
      simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMod] at hGrow
      omega
    · rcases bit_cases r hR with rfl | rfl <;>
        simp only [Nat.mul_one, Nat.reduceAdd, Nat.reduceMod] at hGrow <;> omega
  have hCases : f = 8 ∨ f = 9 := by omega
  refine ⟨hCases, ?_⟩
  rcases hCases with hEight | hNine
  · refine Or.inl ⟨hEight, ?_⟩
    rcases bit_cases s hS with rfl | rfl <;>
      simp only [hEight, Nat.reduceAdd, Nat.reduceMod] at hFlat <;> omega
  · have hSZero : s = 0 := by omega
    refine Or.inr ⟨hNine, hSZero, ?_⟩
    simpa only [hNine, hSZero, Nat.reduceAdd, Nat.reduceMod] using hFlat

/-- Exact sixth output after the SAME growing and flat transitions. -/
theorem zero_epsilon_sixth_scalars
    (g f e delta r s : Nat)
    (hDelta : delta ≤ 1) (hR : r ≤ 1) (hS : s ≤ 1)
    (hNextZero : delta = 0 → r = 0)
    (hGrow : f = (g + delta) % 10 + (9 + 9 * delta + r) % 10)
    (hBack : 0 = (f + s) / 10)
    (hFlat : e = (f + 1) % 10 + (f + s) % 10) :
    (f = 8 ∨ f = 9) ∧
    ((f = 8 ∧ (e = 17 ∨ e = 18)) ∨
      (f = 9 ∧ s = 0 ∧ e = 9)) := by
  exact zero_epsilon_sixth_core g f e delta r s
    hDelta hR hS hNextZero hGrow hBack hFlat

private theorem low_zero_next_sixth_core
    (e c r s : Nat) (hR : r ≤ 1) (hS : s ≤ 1)
    (hE : e = 9 ∨ e = 17 ∨ e = 18)
    (hGrow : c = e % 10 + ((e + r) / 10) % 10)
    (hBack : 0 = (c + s) / 10) : c = 8 ∨ c = 9 := by
  rcases hE with rfl | rfl | rfl <;>
    rcases bit_cases r hR with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod] at hGrow <;> omega

/-- The next growing output retains only eight or nine under its actual zero back carry. -/
theorem low_zero_next_sixth_scalars
    (e c r s : Nat) (hR : r ≤ 1) (hS : s ≤ 1)
    (hE : e = 9 ∨ e = 17 ∨ e = 18)
    (hGrow : c = e % 10 + ((e + r) / 10) % 10)
    (hBack : 0 = (c + s) / 10) : c = 8 ∨ c = 9 := by
  exact low_zero_next_sixth_core e c r s hR hS hE hGrow hBack

/-- Preserve both original port contracts and attach exact sixth-column values. -/
theorem physical_zero_epsilon_sixth
    (g f e c : Nat → Nat) (J M C : Nat)
    (hJ : 6 ≤ J) (hJM : J + 1 = M) (hMC : M + 1 = C)
    (hg : Admissible J g) (hf : Admissible M f)
    (he : Admissible M e) (hc : Admissible C c)
    (hGrowG : carry g J = 1) (hFlatF : carry f M = 0)
    (hGrowE : carry e M = 1)
    (hGPorts : SixNineZeroThetaGrowingPorts g J 0)
    (hFPorts : ZeroFifthIncomingPorts f M 0)
    (hE4 : e 4 = 0) (hELow5 : carry e 5 = 0)
    (hCBack5 : carry c (C - 5) = 0)
    (hGF : ∀ i, i < M → nextColumns g J i = f i)
    (hFE : ∀ i, i < M → nextColumns f M i = e i)
    (hEC : ∀ i, i < C → nextColumns e M i = c i) :
    SixNineZeroThetaGrowingPorts g J 0 ∧
    ZeroFifthIncomingPorts f M 0 ∧
    (f 5 = 8 ∨ f 5 = 9) ∧
    ((f 5 = 8 ∧ (e 5 = 17 ∨ e 5 = 18)) ∨
      (f 5 = 9 ∧ carry f (M - 6) = 0 ∧ e 5 = 9)) ∧
    (c 5 = 8 ∨ c 5 = 9) := by
  have hWidths := later_widths J M C hJ hJM hMC
  have hM6 := hWidths.1
  have hC6 := hWidths.2
  have hJ5 := sixth_active J 5 hJ (by decide)
  have hM5 := sixth_active M 5 hM6 (by decide)
  have hC5 := sixth_active C 5 hC6 (by decide)
  obtain ⟨hG4, hGLow5, hGNextZero⟩ := zero_growing_fifth_ports g J hGPorts
  have hDelta := carry_bounded g J hg.2.2.1 (J - 4) (Nat.sub_le J 4)
  have hGBack5 := carry_bounded g J hg.2.2.1 (J - 5) (Nat.sub_le J 5)
  have hFBack6 := carry_bounded f M hf.2.2.1 (M - 6) (Nat.sub_le M 6)
  have hFLow5 : carry f 5 = 1 := hFPorts.2.1
  have hFBack5Zero : carry f (M - 5) = 0 := hFPorts.2.2.1
  have hDelayG :
      extended g J (J - 5) =
        (9 + 9 * carry g (J - 4) + carry g (J - 5)) % 10 := by
    simpa only [Nat.reduceAdd, Nat.sub_sub, hG4] using
      folded_delay_update g J 4 (sixth_active J 4 hJ (by decide)) hg.2.2.2.1
  have hGEmit := folded_emission_overflow g J 5 hJ5 hGrowG
  rw [hGF 5 hM5, hGLow5, hDelayG] at hGEmit
  have hFReverse : 0 = (f 5 + carry f (M - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hFBack5Zero] using
      (folded_carry_transition f M 5 hM5 hf.2.2.2.1).2
  have hFEmit : e 5 = (f 5 + 1) % 10 + (f 5 + carry f (M - 6)) % 10 := by
    have h := folded_emission_no_overflow f M 5 hM5 hf.2.2.2.1 hFlatF
    rw [hFE 5 hM5] at h
    simpa only [Nat.sub_sub, Nat.reduceAdd, hFLow5] using h
  have hSixth := zero_epsilon_sixth_scalars
    (g 5) (f 5) (e 5) (carry g (J - 4)) (carry g (J - 5))
    (carry f (M - 6)) hDelta hGBack5 hFBack6 hGNextZero
    hGEmit hFReverse hFEmit
  have hEValues : e 5 = 9 ∨ e 5 = 17 ∨ e 5 = 18 := by
    rcases hSixth.2 with hEight | hNine
    · exact Or.inr hEight.2
    · exact Or.inl hNine.2.2
  have hEBack6 := carry_bounded e M he.2.2.1 (M - 6) (Nat.sub_le M 6)
  have hCBack6 := carry_bounded c C hc.2.2.1 (C - 6) (Nat.sub_le C 6)
  have hEReverse : carry e (M - 5) = (e 5 + carry e (M - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition e M 5 hM5 he.2.2.2.1).2
  have hEDelay : extended e M (M - 5) = (e 4 + carry e (M - 5)) % 10 := by
    simpa only [Nat.reduceAdd, Nat.sub_sub] using
      folded_delay_update e M 4 (sixth_active M 4 hM6 (by decide)) he.2.2.2.1
  have hEEmit := folded_emission_overflow e M 5 hM5 hGrowE
  rw [hEC 5 hC5, hELow5, hEDelay, hE4] at hEEmit
  simp only [Nat.add_zero, Nat.zero_add] at hEEmit
  rw [hEReverse] at hEEmit
  have hCReverse : 0 = (c 5 + carry c (C - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hCBack5] using
      (folded_carry_transition c C 5 hC5 hc.2.2.2.1).2
  have hCValues := low_zero_next_sixth_scalars
    (e 5) (c 5) (carry e (M - 6)) (carry c (C - 6))
    hEBack6 hCBack6 hEValues hEEmit hCReverse
  exact ⟨hGPorts, hFPorts, hSixth.1, hSixth.2, hCValues⟩

#print axioms zero_epsilon_sixth_scalars
#print axioms low_zero_next_sixth_scalars
#print axioms physical_zero_epsilon_sixth
end P196.Direct196Nongrowth.Earlier000ZeroEpsilonSixth
