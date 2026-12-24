import P196.Boundaries.Seam76.LocalRestrictions.LeafCompositions
import P196.Boundaries.Seam76.LocalRestrictions.SuffixCarries

/-! Coefficient-only forms of the physical Leaf84 and Leaf88 restrictions. -/
namespace N76LocalRestrictions

open Agent120.Neutral MovingWall N76AssemblyMod11 N76PhysicalBridge

theorem phase28_eleven_requires_large_previous (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (h16 : (Q 28).getD 16 0 = 11) : 9 ≤ (Q 28).getD 15 0 := by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have hp : coefficientAt Q 28 41 = 11 := by
    change (extendedCoeff (edge Q 28) 19 : Int) = 11
    rw [extendedCoeff_eq _ _ (by rw [hlen]; decide)]
    have hc := coeff_eq_seam Q hQ 28 41 (by decide) (by decide)
    change coeff (edge Q 28) 19 = (Q 28).getD 16 0 at hc
    rw [hc, h16]
    rfl
  have hh := physical_leaf84_carry_required Q hQ hE hp
  have hcarry : highCarry (edge Q 28) 18 = 1 := by
    change (extendedHighCarry (edge Q 28) 18 : Int) = 1 at hh
    rw [extendedHighCarry_eq (hE 28 (by decide)) _ (by rw [hlen]; decide)] at hh
    omega
  exact (phase28_previous_carry_iff_of_eleven Q hQ (hE 28 (by decide)) h16).1 hcarry

theorem phase30_five_requires_large_last (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    (h16 : (Q 30).getD 16 0 = 5) : 9 ≤ (Q 30).getD 17 0 := by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have hp : coefficientAt Q 30 41 = 5 := by
    change (extendedCoeff (edge Q 30) 19 : Int) = 5
    rw [extendedCoeff_eq _ _ (by rw [hlen]; decide)]
    have hc := coeff_eq_seam Q hQ 30 41 (by decide) (by decide)
    change coeff (edge Q 30) 19 = (Q 30).getD 16 0 at hc
    rw [hc, h16]
    rfl
  have hh := physical_leaf88_carry_required Q hQ hE hp
  have hcarry : highCarry (edge Q 30) 20 = 1 := by
    change (extendedHighCarry (edge Q 30) 20 : Int) = 1 at hh
    rw [extendedHighCarry_eq (hE 30 (by decide)) _ (by rw [hlen]; decide)] at hh
    omega
  exact (phase30_last_carry_iff Q hQ (hE 30 (by decide))).1 hcarry

#print axioms phase28_eleven_requires_large_previous
#print axioms phase30_five_requires_large_last
end N76LocalRestrictions
