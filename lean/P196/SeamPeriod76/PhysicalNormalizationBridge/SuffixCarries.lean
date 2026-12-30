import P196.SeamPeriod76.PhysicalNormalizationBridge.Ports

/-! A literal coefficient interpretation of the two carry choices in leaf162. -/
namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11

theorem highCarry_one_of_ge_nine {E : MWEdge}
    (hE : mwedgeOK 10 E = true) (i : Nat) (hi : i < E.J.length)
    (hc : 9 ≤ coeff E i) (hn : highCarry E (i + 1) = 1) :
    highCarry E i = 1 := by
  have hb := coeff_le hE i
  rw [highCarry_step E i hi, hn]
  omega

theorem phase30_two_carries_iff_suffix (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : mwedgeOK 10 (edge Q 30) = true) :
    (highCarry (edge Q 30) 19 = 1 ∧ highCarry (edge Q 30) 20 = 1) ↔
      (9 ≤ (Q 30).getD 16 0 ∧ 9 ≤ (Q 30).getD 17 0) := by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have h16 : coeff (edge Q 30) 19 = (Q 30).getD 16 0 :=
    coeff_eq_seam Q hQ 30 41 (by decide) (by decide)
  have h17 : coeff (edge Q 30) 20 = (Q 30).getD 17 0 :=
    coeff_eq_seam Q hQ 30 42 (by decide) (by decide)
  have hend : highCarry (edge Q 30) 21 = 1 := by
    have h := highCarry_end Q 30 hE
    rw [hlen] at h
    exact h
  constructor
  · rintro ⟨h19, h20⟩
    have hs19 := highCarry_step (edge Q 30) 19 (by omega)
    have hs20 := highCarry_step (edge Q 30) 20 (by omega)
    rw [show 19 + 1 = 20 by decide, h19, h20, h16] at hs19
    rw [show 20 + 1 = 21 by decide, h20, hend, h17] at hs20
    constructor <;> omega
  · rintro ⟨hs16, hs17⟩
    have h20 : highCarry (edge Q 30) 20 = 1 :=
      highCarry_one_of_ge_nine hE 20 (by omega) (by rw [h17]; exact hs17) hend
    have h19 : highCarry (edge Q 30) 19 = 1 :=
      highCarry_one_of_ge_nine hE 19 (by omega) (by rw [h16]; exact hs16) h20
    exact ⟨h19, h20⟩

#print axioms highCarry_one_of_ge_nine
#print axioms phase30_two_carries_iff_suffix
end N76PhysicalBridge
