import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineAge
import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSixthColumnReturn
import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSharpWidths

/-!
SOURCE_ONLY_NATIVE_PENDING.

The derived age-at-least-twelve result removes the caller-age premise.
The existing canonical sixth-column theorem supplies one tuple of four
actual predecessors. The sharp-width theorem applies to exactly that
tuple and its complete finite joins.

The SAME c is canonical at orbit(orbit196(k-4),1), hence at orbit196(k-3).
Its C>=14 and the accepted bound2*C<=(k-3)+7 force k>=24.
The full prior canonical result is retained and target L>=14 follows.
No new representative, census, occurrence or native claim is introduced.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSharpAge

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineAge
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSixthColumnReturn
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSharpWidths

set_option autoImplicit false
set_option Elab.async false

theorem actual196_ten_four_eighteen_nine_sharp_age
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncomingSixth (orbit 196 (k - 4)) d L ∧
    24 ≤ k ∧ 14 ≤ L := by
  have hk12 := actual196_ten_four_eighteen_nine_age_at_least_twelve
    k d L hd hL h0 h1 h2 h3
  have hOld := actual196_ten_four_eighteen_nine_sixth_column_return
    k d L (by omega) hd hL h0 h1 h2 h3
  have hRetained := hOld
  obtain ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,
    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba,
    hCB, hcb, hVC, hvc, hSixth⟩ := hOld
  have hSharp := four_incoming_ten_four_eighteen_nine_sharp_widths
    (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)
    V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba
    (by rw [hAL]; exact hL)
    ((hda 0 (by omega)).symm.trans h0)
    ((hda 1 (by omega)).symm.trans h1)
    ((hda 2 (by omega)).symm.trans h2)
    ((hda 3 (by omega)).symm.trans h3)
  obtain ⟨hRawSixth, hC14, hV13, hCV, hBC, hAC, hTargetEq, hTarget14⟩ := hSharp
  have hIndex : k - 4 + 1 = k - 3 := by omega
  have hTime : orbit (orbit 196 (k - 4)) 1 = orbit 196 (k - 3) := by
    have h := (LychrelCertificates.orbit_add 196 (k - 4) 1).symm
    simpa only [hIndex] using h
  have hcActual : Canonical (orbit 196 (k - 3)) c C := by
    rw [← hTime]
    exact hc
  obtain ⟨e, W, he, hLower, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (k - 3)
  have hWC : W = C :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 (k - 3)) e W he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical
          (orbit 196 (k - 3)) c C hcActual)
  have hCUpper : 2 * C ≤ (k - 3) + 7 := by
    simpa only [hWC] using hUpper
  have hk24 : 24 ≤ k := by omega
  have hL14 : 14 ≤ L := by
    simpa only [hAL] using hTarget14
  exact ⟨hRetained, hk24, hL14⟩

#print axioms actual196_ten_four_eighteen_nine_sharp_age

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSharpAge
