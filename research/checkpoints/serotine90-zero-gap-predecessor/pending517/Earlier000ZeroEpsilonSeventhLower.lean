import P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthSeventeen

/-! SOURCE_ONLY_UNCOMPILED.
The SAME retained E/C/R/B history has R6>=16 and hence B6>=13.
The complete earlier23-input result is reused, not recomputed. -/
namespace P196.Direct196Nongrowth.Earlier000ZeroEpsilonSeventhLower
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000ZeroEpsilonFifthSeventeen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem seventh_active (M C : Nat) (hM : 7 ≤ M) (hMC : M + 1 = C) :
    6 < C := by omega

theorem large_flat_seventh_lower
    (r x : Nat) (hLower : 16 ≤ r) (hUpper : r ≤ 18) (hBit : x ≤ 1) :
    13 ≤ (r + 1) % 10 + (r + x) % 10 := by
  omega

theorem physical_eighteen_to_large_seventh
    (e c r b : Nat → Nat) (M C : Nat)
    (hM : 7 ≤ M) (hMC : M + 1 = C)
    (he : Admissible M e) (hc : Admissible C c) (hr : Admissible C r)
    (hGrowE : carry e M = 1) (hFlatC : carry c C = 0)
    (hFlatR : carry r C = 0)
    (hE5 : e 5 = 18) (hEL6 : carry e 6 = 1)
    (hCL6 : carry c 6 = 0) (hCB6 : carry c (C - 6) = 0)
    (hR5 : r 5 = 18) (hRL5 : carry r 5 = 0)
    (hEC : ∀ i, i < C → nextColumns e M i = c i)
    (hCR : ∀ i, i < C → nextColumns c C i = r i)
    (hRB : ∀ i, i < C → nextColumns r C i = b i) :
    (8 ≤ c 6 ∧ 16 ≤ r 6 ∧ carry r (C - 6) = 1 ∧ b 5 = 17) ∧ 13 ≤ b 6 := by
  have hOld := physical_eighteen_to_seventeen e c r b M C hM hMC
    he hc hr hGrowE hFlatC hFlatR hE5 hEL6 hCL6 hCB6 hR5 hRL5 hEC hCR hRB
  have hC6 : 6 < C := seventh_active M C hM hMC
  have hRL6 : carry r 6 = 1 := by
    rw [carry, hR5, hRL5]
  have hInner := carry_bounded r C hr.2.2.1 (C - 7) (Nat.sub_le C 7)
  have hEmission : b 6 = (r 6 + 1) % 10 + (r 6 + carry r (C - 7)) % 10 := by
    simpa only [hRB 6 hC6, hRL6, Nat.sub_sub, Nat.reduceAdd] using
      folded_emission_no_overflow r C 6 hC6 hr.2.2.2.1 hFlatR
  have hLower : 13 ≤ b 6 := by
    rw [hEmission]
    exact large_flat_seventh_lower (r 6) (carry r (C - 7))
      hOld.2.1 (hr.2.2.1 6 hC6) hInner
  exact ⟨hOld, hLower⟩

#print axioms large_flat_seventh_lower
#print axioms physical_eighteen_to_large_seventh
end P196.Direct196Nongrowth.Earlier000ZeroEpsilonSeventhLower
