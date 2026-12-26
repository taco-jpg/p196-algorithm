import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSharpAge
import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineWidthThirteenShape
import P196.Actual196NongrowthAdjacency.ZeroGapOddThirteenResidues
import P196.Agent119EightFamilies.TemporalResidues

/-!
SOURCE_ONLY_NATIVE_PENDING.

The existing sharp-age theorem supplies the complete SAME canonical history.
At its remaining width14 boundary, the oldest row has width13. The public
centre-shape theorem and the public canonical residue theorem then force
that actual older number to be divisible by3, contradicting the imported
orbit196 invariant. The full canonical history is retained unchanged.

The imported Agent423 invariant uses the existing accepted TemporalResidues
source and original compiled products. Current runtime admission is separate.
No new representative, caller age, census or occurrence claim is added.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineResidueAge

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSharpAge
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineSixthColumnReturn
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineWidthThirteenShape
open P196.Actual196NongrowthAdjacency.ZeroGapOddThirteenResidues

set_option autoImplicit false
set_option Elab.async false

theorem actual196_ten_four_eighteen_nine_age_at_least_twenty_six
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncomingSixth (orbit 196 (k - 4)) d L ∧
    26 ≤ k ∧ 15 ≤ L := by
  obtain ⟨hOld, hk24, hL14⟩ := actual196_ten_four_eighteen_nine_sharp_age
    k d L hd hL h0 h1 h2 h3
  have hRetained := hOld
  obtain ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,
    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba,
    hCB, hcb, hVC, hvc, hSixth⟩ := hOld
  have hRaw := hSixth.1.1
  obtain ⟨hBAeq, hCBeq, hClock, haProfile, hbProfile, hcProfile,
    hV8, hThird, hFourth⟩ := hRaw
  have haNG : carry (columnSum a A) A = 0 := haProfile.2.2.1
  have hAeq : A = L := by
    simpa only [nextWidth, haNG, if_true] using hAL
  have hCeq : C = L := by omega
  have hVplus : V + 1 = C := hClock.2.2.1
  have hVnot13 : V ≠ 13 := by
    intro hV13
    have hWidth := four_incoming_ten_four_eighteen_nine_width_thirteen_center_shape
      (columnSum v V) (columnSum c C) (columnSum b B) (columnSum a A)
      V C B A hvAdm hcAdm hbAdm haAdm hVC hCB hBA hvc hcb hba
      (by rw [hAL]; exact hL)
      ((hda 0 (by omega)).symm.trans h0)
      ((hda 1 (by omega)).symm.trans h1)
      ((hda 2 (by omega)).symm.trans h2)
      ((hda 3 (by omega)).symm.trans h3)
      hV13
    obtain ⟨hPrior, hC14, hB14, hA14, hShape⟩ := hWidth
    have hv13 : Canonical (orbit 196 (k - 4)) v 13 := by
      simpa only [hV13] using hv
    have hShape13 : WidthThirteenCenterShape (columnSum v 13) := by
      simpa only [hV13] using hShape
    obtain ⟨hv0, hv1, hv2, hv3, hvEven, hCases⟩ := hShape13
    have hCentrePair : columnSum v 13 6 = 2 * v 6 := by
      change v 6 + v 6 = 2 * v 6
      omega
    have hCentreHalf : columnSum v 13 6 / 2 = v 6 := by
      rw [hCentrePair]
      omega
    change CentreShape (columnSum v 13 3) (columnSum v 13 4)
      (columnSum v 13 5) (columnSum v 13 6 / 2) at hCases
    have hDigitShape : CentreShape (columnSum v 13 3) (columnSum v 13 4)
        (columnSum v 13 5) (v 6) := by
      simpa only [hCentreHalf] using hCases
    have h11 : orbit 196 (k - 4) % 11 = 0 :=
      AstraModular.orbit_mod11_eq_zero_of_six_le
        196 (k - 4) (by decide) (by omega)
    have h3zero : orbit 196 (k - 4) % 3 = 0 :=
      canonical_thirteen_profile_mod_eleven_forces_mod_three
        (orbit 196 (k - 4)) v hv13 hv0 hv1 hv2 hv3 hDigitShape h11
    exact Agent423.TemporalResidues.orbit196_mod3_nonzero (k - 4) h3zero
  have hL15 : 15 ≤ L := by omega
  have hC15 : 15 ≤ C := by omega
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
  have hCUpperActual : 2 * C ≤ k + 4 := by omega
  have hk26 : 26 ≤ k := by omega
  exact ⟨hRetained, hk26, hL15⟩

#print axioms actual196_ten_four_eighteen_nine_age_at_least_twenty_six

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineResidueAge
