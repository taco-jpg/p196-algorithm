import P196.Direct196Nongrowth.TwoIncoming1110Prefix

/-!
# A fifth-coefficient lower bound on the actual196 orbit

INACTIVE SOURCE DRAFT: native compilation, official same-object replay,
and the complete imported type/axiom audit are pending. The directly
imported TwoIncoming1110Prefix module also remains native-verification
pending; its independent source review does not replace that gate.

The accepted numeric196 width bound derives the required clock margin.
The earlier canonical row is exactly orbit196(t-2), and the complete
two-step representation retains both actual intervening widths.
No current growth, first-hit, or original1110 premise is assumed.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal OverflowCarryNormalization Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- If the first four paired coefficients of a complete actual196 row
are18,1,1,1, its fifth coefficient is at least3. The clock margin is derived
from the accepted width bound, not supplied as an extra hypothesis. -/
theorem actual196_18_1_1_1_fifth_ge_three
    (t L : Nat) (d r : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hL : 5 ≤ L)
    (h0 : r 0 = 18) (h1 : r 1 = 1)
    (h2 : r 2 = 1) (h3 : r 3 = 1) :
    3 ≤ r 4 := by
  obtain ⟨g, W, hg, _, hup⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hWL : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) g W hg).symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) d L hcan)
  have ht : 3 ≤ t := by omega

  obtain ⟨f, U, hf⟩ := canonical_exists (orbit 196 (t - 2))
    (orbit_positive 196 (by decide) (t - 2))
  let p : Nat → Nat := columnSum f U
  have hp : Admissible U p :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) f U hf
  obtain ⟨e, he, her⟩ := iterPairs_representation
    (orbit 196 (t - 2)) f p U 2 hf (fun _ _ => rfl)
  change Canonical (orbit (orbit 196 (t - 2)) 2) e
    (nextWidth (nextColumns p U) (nextWidth p U)) at he
  change ∀ j, j < nextWidth (nextColumns p U) (nextWidth p U) →
    columnSum e (nextWidth (nextColumns p U) (nextWidth p U)) j =
      nextColumns (nextColumns p U) (nextWidth p U) j at her
  have htime : t - 2 + 2 = t := by omega
  rw [← LychrelCertificates.orbit_add, htime] at he
  have hw : nextWidth (nextColumns p U) (nextWidth p U) = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) e
      (nextWidth (nextColumns p U) (nextWidth p U)) he).symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) d L hcan)
  rw [hw] at he her
  have hdigits : ∀ j, j < L → e j = d j :=
    DecimalDigits.value_injective e d L he.2.1 hcan.2.1
      (he.2.2.2.trans hcan.2.2.2.symm)
  have hcolumns : ∀ j, j < L →
      nextColumns (nextColumns p U) (nextWidth p U) j = r j := by
    intro j hj
    calc
      nextColumns (nextColumns p U) (nextWidth p U) j =
          columnSum e L j := (her j hj).symm
      _ = columnSum d L j := by
        simp only [columnSum, reflected]
        rw [hdigits j hj, hdigits (L - 1 - j) (by omega)]
      _ = r j := hrep j hj

  have hbound := two_actual_edges_18_1_1_1_fifth_ge_three
    p U hp (by omega)
    ⟨(hcolumns 0 (by omega)).trans h0,
      (hcolumns 1 (by omega)).trans h1,
      (hcolumns 2 (by omega)).trans h2,
      (hcolumns 3 (by omega)).trans h3⟩
  simpa only [hcolumns 4 (by omega)] using hbound

#print axioms Direct196Nongrowth.actual196_18_1_1_1_fifth_ge_three

end Direct196Nongrowth
