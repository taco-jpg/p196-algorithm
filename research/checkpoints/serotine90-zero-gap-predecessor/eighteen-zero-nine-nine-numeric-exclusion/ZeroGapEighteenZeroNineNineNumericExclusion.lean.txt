import P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion

/-!
Transfer the physical twelve-edge prefix obstruction to canonical numeric
reverse-and-add histories using existing Foundation representation and width APIs.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The canonical pair-column word after twelve actual numeric steps cannot
begin18,0,9,9 when its final width is at least16. The initial width bound follows
from the existing width-count identity. -/
theorem canonical_after_twelve_not_eighteen_zero_nine_nine
    (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hstart : Canonical n d W)
    (hfinal : Canonical (orbit n 12) e L) (hL : 16 ≤ L)
    (hp0 : columnSum e L 0 = 18) (hp1 : columnSum e L 1 = 0)
    (hp2 : columnSum e L 2 = 9) (hp3 : columnSum e L 3 = 9) : False := by
  let q0 : Nat → Nat := columnSum d W
  let q : Nat → Nat → Nat := fun t => (iterPairs q0 W t).2
  let width : Nat → Nat := fun t => (iterPairs q0 W t).1
  obtain ⟨f, hf, hrep⟩ :=
    iterPairs_representation n d q0 W 12 hstart (fun _ _ => rfl)
  have hwidth : (iterPairs q0 W 12).1 = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit n 12) f (iterPairs q0 W 12).1 hf).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit n 12) e L hfinal)
  have hfL : Canonical (orbit n 12) f L := by
    simpa only [hwidth] using hf
  have hpairs : ∀ i, i < L → columnSum f L i = columnSum e L i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (orbit n 12) (orbit n 12) f e L hfL hfinal).mp rfl
  have hterminal : ∀ i, i < L → q 12 i = columnSum e L i := by
    intro i hi
    have hi' : i < (iterPairs q0 W 12).1 := by omega
    have hr := hrep i hi'
    rw [hwidth] at hr
    exact hr.symm.trans (hpairs i hi)
  have hW : 4 ≤ W := by
    have hc := DecimalWidthGrowth.width_count_identity q0 W 12
    rw [hwidth] at hc
    omega
  have ha0 : Admissible (width 0) (q 0) :=
    NormalizationBridge.canonical_admissible n d W hstart
  exact eighteen_zero_nine_nine_has_no_twelve_predecessors q width ha0 hW
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    ((hterminal 0 (by omega)).trans hp0)
    ((hterminal 1 (by omega)).trans hp1)
    ((hterminal 2 (by omega)).trans hp2)
    ((hterminal 3 (by omega)).trans hp3)

/-- Every canonical196 iterate at time at least50 avoids pair-column prefix
18,0,9,9. This excludes one prefix, without asserting palindrome avoidance. -/
theorem actual196_after_fifty_not_eighteen_zero_nine_nine
    (k : Nat) (hk : 50 ≤ k) (e : Nat → Nat) (L : Nat)
    (hfinal : Canonical (orbit 196 k) e L)
    (hp0 : columnSum e L 0 = 18) (hp1 : columnSum e L 1 = 0)
    (hp2 : columnSum e L 2 = 9) (hp3 : columnSum e L 3 = 9) : False := by
  obtain ⟨f, V, hf, hlo, _⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hVL : V = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) f V hf).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 k) e L hfinal)
  have hL : 16 ≤ L := by omega
  obtain ⟨d, W, hd⟩ := canonical_exists (orbit 196 (k-12))
    (orbit_positive 196 (by decide) (k-12))
  have hsplit : orbit (orbit 196 (k-12)) 12 = orbit 196 k := by
    rw [← LychrelCertificates.orbit_add]
    congr 1
    omega
  have he : Canonical (orbit (orbit 196 (k-12)) 12) e L := by
    rw [hsplit]
    exact hfinal
  exact canonical_after_twelve_not_eighteen_zero_nine_nine
    (orbit 196 (k-12)) d e W L hd he hL hp0 hp1 hp2 hp3

#print axioms canonical_after_twelve_not_eighteen_zero_nine_nine
#print axioms actual196_after_fifty_not_eighteen_zero_nine_nine

end P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion
