import Lean
import P196.Direct196Overflow.BForbiddenEightTwoPair

/-! SOURCE_ONLY_UNCOMPILED.
Exact five-column flat predecessor of the surviving P row.
The fifth output 9 retains both neutral-nine and ordinary inverse branches. -/
namespace P196.Direct196Nongrowth.Earlier000SixteenThirteenSevenFlat
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice (nongrowing_uncons nongrowing_prefix)
open Actual196FourteenSourceEighteenZeroReturn (forward_head_gt_ten_nongrowing)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "accepted780ActualNongrowingThree" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BForbiddenEightTwoPair
    `Direct196Overflow.BForbiddenEightTwoPair.actual_nongrowing_relation))

private theorem ninth_one_zero_corner (a z : Nat)
    (_ha : a < 19) (hz : z < 2) (hy : SevenColumn.carry a z = 0)
    (hv : 9 = SevenColumn.lowDigit a 1 + SevenColumn.lowDigit a z) :
    (a = 4 ∧ z = 0) ∨ (a = 9 ∧ z = 0) := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  omega

private theorem ninth_zero_zero_corner (a z : Nat)
    (ha : a < 19) (hz : z < 2) (hy : SevenColumn.carry a z = 0)
    (hv : 9 = SevenColumn.lowDigit a 0 + SevenColumn.lowDigit a z) :
    a = 4 ∧ z = 1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  omega

/-- The complete correlated five-column inverse, including the exceptional 9. -/
theorem nongrowing_sixteen_thirteen_seven_five
    (b : Nat) (s : List Nat) (hb : b < 2)
    (h : NoOverflow [16,13,7+9*b,15,9] s 0 0) :
    (b = 0 ∧ (s = [8,6,13,17,4] ∨ s = [8,6,13,17,9])) ∨
      (b = 1 ∧ s = [8,6,18,7,4]) := by
  obtain ⟨A,u,s1,hs0,hA,hu,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hAdata := nongrowing_inverse_unique 16 A 0 0 u
    (by decide) (by decide) (by decide) hA (by decide) hu hy0 hv0
  have hA8 : A = 8 := by simpa using hAdata.1
  have hu0 : u = 0 := by simpa using hAdata.2.1
  rw [hAdata.2.2,hu0] at tail0
  obtain ⟨B,v,s2,hs1,hB,hv,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hBdata := nongrowing_inverse_unique 13 B 0 0 v
    (by decide) (by decide) (by decide) hB (by decide) hv hy1 hv1
  have hB6 : B = 6 := by simpa using hBdata.1
  have hvOne : v = 1 := by simpa using hBdata.2.1
  rw [hBdata.2.2,hvOne] at tail1
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hCdata := nongrowing_inverse_unique (7+9*b) C 0 1 w
    (by omega) (by omega) (by omega) hC (by decide) hw hy2 hv2
  rw [hCdata.2.2] at tail2
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hDdata := nongrowing_inverse_unique 15 D 1 w z
    (by decide) (by decide) (by decide) hD (by decide) hz hy3 hv3
  have hz0 : z = 0 := by simpa using hDdata.2.1
  rw [hDdata.2.2,hz0] at tail3
  obtain ⟨E,n,s5,hs4,hE,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hs5 : s5 = [] := by cases tail4; rfl
  have hs : s = [A,B,C,D,E] := by rw [hs0,hs1,hs2,hs3,hs4,hs5]
  rcases (by omega : b = 0 ∨ b = 1) with hb0 | hb1
  · have hC13 : C = 13 := by simpa [hb0] using hCdata.1
    have hw1 : w = 1 := by simpa [hb0] using hCdata.2.1
    have hD17 : D = 17 := by simpa [hw1] using hDdata.1
    have hEchoices := ninth_one_zero_corner E n hE hn hy4
      (by simpa only [hw1] using hv4)
    rcases hEchoices with hE4 | hE9
    · exact Or.inl ⟨hb0,Or.inl (by simpa only [hA8,hB6,hC13,hD17,hE4.1] using hs)⟩
    · exact Or.inl ⟨hb0,Or.inr (by simpa only [hA8,hB6,hC13,hD17,hE9.1] using hs)⟩
  · have hC18 : C = 18 := by simpa [hb1] using hCdata.1
    have hw0 : w = 0 := by simpa [hb1] using hCdata.2.1
    have hD7 : D = 7 := by simpa [hw0] using hDdata.1
    have hE4 := ninth_zero_zero_corner E n hE hn hy4
      (by simpa only [hw0] using hv4)
    exact Or.inr ⟨hb1,by simpa only [hA8,hB6,hC18,hD7,hE4.1] using hs⟩

/-- Reuse the accepted actual predecessor utility and keep its SAME witness. -/
theorem actual_sixteen_thirteen_seven_five_flat_predecessor
    (t L b : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hpref : wordPrefix (columnSum d L) 5 = [16,13,7+9*b,15,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      Admissible K (columnSum e K) ∧ K = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      carry (columnSum e K) K = 0 ∧
      NoOverflow [16,13,7+9*b,15,9] (wordPrefix (columnSum e K) 5) 0 0 ∧
      ((b = 0 ∧
        (wordPrefix (columnSum e K) 5 = [8,6,13,17,4] ∨
         wordPrefix (columnSum e K) 5 = [8,6,13,17,9])) ∨
       (b = 1 ∧ wordPrefix (columnSum e K) 5 = [8,6,18,7,4])) := by
  have hp3 : wordPrefix (columnSum d L) 3 = [16,13,7+9*b] := by
    have hh := congrArg (fun xs : List Nat => xs.take 3) hpref
    change wordPrefix (columnSum d L) 3 = [16,13,7+9*b] at hh
    exact hh
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho,_hno3⟩ :=
    accepted780ActualNongrowingThree t L 16 13 (7+9*b) d (by omega) hd hp3
      (by
        intro q J ha _hJ image
        have first : nextColumns q J 0 = 16 :=
          congrArg (fun xs : List Nat => xs.getD 0 0) image
        exact forward_head_gt_ten_nongrowing q J ha (by omega))
  have ha : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have himage : wordPrefix (nextColumns (columnSum e K) K) 5 =
      wordPrefix (columnSum d L) 5 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  have hno := nongrowing_prefix (columnSum e K) K 5 [16,13,7+9*b,15,9]
    ha (by omega) ho (himage.trans hpref)
  have hCases := nongrowing_sixteen_thirteen_seven_five
    b (wordPrefix (columnSum e K) 5) hb hno
  exact ⟨e,K,he,ha,hKL,by omega,hwidth,hcols,ho,hno,hCases⟩

#print axioms nongrowing_sixteen_thirteen_seven_five
#print axioms actual_sixteen_thirteen_seven_five_flat_predecessor
end P196.Direct196Nongrowth.Earlier000SixteenThirteenSevenFlat
