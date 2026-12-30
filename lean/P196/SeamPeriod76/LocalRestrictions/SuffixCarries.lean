import P196.SeamPeriod76.PhysicalNormalizationBridge.SuffixCarries

/-! Actual carry interpretations for the saved Leaf84 and Leaf88 branches.
These are raw pair coefficients, before ordinary decimal normalization. -/
namespace N76LocalRestrictions

open Agent120.Neutral MovingWall N76AssemblyMod11 N76PhysicalBridge

theorem phase30_last_carry_iff (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : mwedgeOK 10 (edge Q 30) = true) :
    highCarry (edge Q 30) 20 = 1 ↔ 9 ≤ (Q 30).getD 17 0 := by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have hc : coeff (edge Q 30) 20 = (Q 30).getD 17 0 :=
    coeff_eq_seam Q hQ 30 42 (by decide) (by decide)
  have hend : highCarry (edge Q 30) 21 = 1 := by
    have h := highCarry_end Q 30 hE
    rw [hlen] at h
    exact h
  have hs := highCarry_step (edge Q 30) 20 (by omega)
  have hb := coeff_le hE 20
  rw [show 20 + 1 = 21 by decide, hend, hc] at hs
  rw [hc] at hb
  omega

theorem phase28_next_carry_of_eleven (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : mwedgeOK 10 (edge Q 28) = true)
    (h16 : (Q 28).getD 16 0 = 11) :
    highCarry (edge Q 28) 19 = 1 := by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have hc : coeff (edge Q 28) 19 = (Q 28).getD 16 0 :=
    coeff_eq_seam Q hQ 28 41 (by decide) (by decide)
  have hb := highCarry_le hE 20
  have hs := highCarry_step (edge Q 28) 19 (by omega)
  rw [show 19 + 1 = 20 by decide, hc, h16] at hs
  omega

theorem phase28_previous_carry_iff_of_eleven (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : mwedgeOK 10 (edge Q 28) = true)
    (h16 : (Q 28).getD 16 0 = 11) :
    highCarry (edge Q 28) 18 = 1 ↔ 9 ≤ (Q 28).getD 15 0 := by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have hc : coeff (edge Q 28) 18 = (Q 28).getD 15 0 :=
    coeff_eq_seam Q hQ 28 40 (by decide) (by decide)
  have hn := phase28_next_carry_of_eleven Q hQ hE h16
  have hs := highCarry_step (edge Q 28) 18 (by omega)
  have hb := coeff_le hE 18
  rw [show 18 + 1 = 19 by decide, hn, hc] at hs
  rw [hc] at hb
  omega

#print axioms phase30_last_carry_iff
#print axioms phase28_next_carry_of_eleven
#print axioms phase28_previous_carry_iff_of_eleven
end N76LocalRestrictions
