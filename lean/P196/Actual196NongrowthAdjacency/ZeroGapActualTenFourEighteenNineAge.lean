import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric
import P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn

/-!
SOURCE_ONLY_NATIVE_PENDING.

The supplied actual196 canonical row has target prefix10/4/18/9.
The accepted numeric width bound first derives positive orbit time.
The SAME one-step incoming profile then supplies a canonical predecessor
of width at least9 at time k-1, forcing k at least12.

The second endpoint removes the caller-age premise from the existing
four-incoming attachment. It retains the caller's d and L and the complete
CanonicalFourIncoming result. No finite orbit computation, extra ancestor
assumption, occurrence claim or native verification is introduced.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineAge

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingNumeric
open P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineFourIncomingReturn

set_option autoImplicit false
set_option Elab.async false

private theorem actual196_canonical_width_upper
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 k) d L) :
    2 * L ≤ k + 7 := by
  obtain ⟨e, W, he, hLower, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hWL : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 k) e W he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical
          (orbit 196 k) d L hd)
  simpa only [hWL] using hUpper

theorem actual196_ten_four_eighteen_nine_age_at_least_twelve
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    12 ≤ k := by
  have hTargetWidth := actual196_canonical_width_upper k d L hd
  have hk : 1 ≤ k := by omega
  obtain ⟨a, V, v, ha, hv, hvAdm, hVL, hW, hjoin, hV4, hV9, hRest⟩ :=
    actual196_ten_four_eighteen_nine_incoming_profile
      k d L hk hd hL h0 h1 h2 h3
  have hPredecessorWidth :=
    actual196_canonical_width_upper (k - 1) a V ha
  omega

theorem actual196_ten_four_eighteen_nine_return_without_age
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10)
    (h1 : columnSum d L 1 = 4)
    (h2 : columnSum d L 2 = 18)
    (h3 : columnSum d L 3 = 9) :
    CanonicalFourIncoming (orbit 196 (k - 4)) d L := by
  have hk12 := actual196_ten_four_eighteen_nine_age_at_least_twelve
    k d L hd hL h0 h1 h2 h3
  exact actual196_ten_four_eighteen_nine_return
    k d L (by omega) hd hL h0 h1 h2 h3

#print axioms actual196_ten_four_eighteen_nine_age_at_least_twelve
#print axioms actual196_ten_four_eighteen_nine_return_without_age

end P196.Actual196NongrowthAdjacency.ZeroGapActualTenFourEighteenNineAge
