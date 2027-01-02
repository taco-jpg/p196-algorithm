import Lean
import P196.Actual196TwoFourteenPZeroAOneNineNineEleven

/-!
Connected refinement of the exceptional source-nine branch of the pending
NineNineElevenNineBitHistory. The already admitted forced-growing
[2,7,7] history rules out fourth fourteen, just as the prior source
rules out fourth thirteen. No prior source/object is rebuilt.
This is a new source-only candidate, not a native PASS.
-/
namespace Actual196FourFourteenFifteenNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196TwoFourteenPZeroAOne

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fourteenNinePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.Name.num
    (`_private ++ `P196.Actual196TwoFourteenPZeroAOneNineNineEleven) 0 ++
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

private theorem two_seven_seven_fourteen_growing_impossible
    (s : List Nat) (h : OverflowTail [7,7,14] s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,r,_s3,_hs3,_hc,hr,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 2 z b w r
    (by decide) (by decide) hz hb hw hr hy2 hv2 hy3
  rw [hlow1,hlow2,heq2] at hv3
  rw [heq2] at hy3
  have hbound := growing_output_bounds 2 w 14 c r hw hr hy3 hv3
  omega

theorem actual_two_seven_seven_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,7,7,14]) : False := by
  have ht := Actual196FourteenSourceNineReturnSlice.actual_width_five_three t L d hL hd
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3 = [2,7,7] at hp3
  obtain ⟨e,K,he,hKL,hw,hcols,ho⟩ :=
    (fourteenNinePrior% actual_two_seven_seven_growing_predecessor)
      t L d (by omega) (by omega) hd hp3
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 2 [7,7,14] (by decide) (by decide)
    two_seven_seven_fourteen_growing_impossible q K ha (by change 4 ≤ K; omega) hip
  change DecimalDigits.carry q K = 1 at ho
  omega

private theorem four_fourteen_fifteen_nine_growing_impossible
    (s : List Nat) (h : OverflowTail [14,15,9] s 13 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hz' : z = 0 ∨ z = 1 := by omega
  have hmod := Nat.mod_lt (a+1) (by decide : 0 < 10)
  rcases hz' with rfl | rfl <;>
    simp only [SevenColumn.lowDigit] at hv <;> omega

private theorem four_fourteen_fifteen_nine_nongrowing_sources
    (s : List Nat) (h : NoOverflow [4,14,15,9] s 0 0) :
    s = [2,7,7,9] ∨ s = [2,7,7,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 7 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 7 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases (fourteenNinePrior% nine_zero_one_sources) a3 z3 ha3 hz3 hy3 hv3 with h9 | h14
  · cases tail3
    left
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h9.1]
  · cases tail3
    right
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h14.1]

theorem actual_four_fourteen_fifteen_nine_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,14,15,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [4,14,15,9] (wordPrefix (columnSum e K) 4) 0 0 ∧
      wordPrefix (columnSum e K) 4 = [2,7,7,9] := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [4,14,15,9] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 4 [14,15,9] (by decide) (by decide)
      four_fourteen_fifteen_nine_growing_impossible q K ha
      (by change 4 ≤ K; omega) hprefix
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 14 15 9 d hL hd hp hmode
  rcases four_fourteen_fifteen_nine_nongrowing_sources _ hno with h9 | h14
  · exact ⟨e,K,he,hKL,hw,hcols,ho,hno,h9⟩
  · exact False.elim (actual_two_seven_seven_fourteen_impossible
      (t-1) K e (by omega) he h14)

end Actual196FourFourteenFifteenNineHistory

#print axioms Actual196FourFourteenFifteenNineHistory.actual_two_seven_seven_fourteen_impossible
#print axioms Actual196FourFourteenFifteenNineHistory.actual_four_fourteen_fifteen_nine_predecessor
