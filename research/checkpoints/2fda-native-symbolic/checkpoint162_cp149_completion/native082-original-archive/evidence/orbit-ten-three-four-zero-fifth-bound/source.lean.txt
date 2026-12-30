import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
A bounded actual incoming restriction for the remaining B1 growing-terminal
research. The actual prefix [10,3,4,0,F] keeps its canonical witness and has
F at most 10. In particular the emitted-ten boundary is not discarded.
The accepted equal-balance API is reused without a copied proof.
-/
namespace Actual196TenThreeFourZeroFifthRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_ten_three_four_zero_false
    (s : List Nat) (h : NoOverflow [10,3,4,0] s 0 0) : False := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hap : a = 5 ∧ p = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases hap with ⟨ha5,hp0⟩
  rw [ha5,hp0] at tail0
  change NoOverflow [3,4,0] s1 0 0 at tail0
  obtain ⟨b,q,s2,_hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have hbq : b = 1 ∧ q = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases hbq with ⟨hb1,hq1⟩
  rw [hb1,hq1] at tail1
  change NoOverflow [4,0] s2 0 1 at tail1
  obtain ⟨c,r,s3,_hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have hcr : c = 12 ∧ r = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases hcr with ⟨hc12,hr0⟩
  rw [hc12,hr0] at tail2
  change NoOverflow [0] s3 1 0 at tail2
  obtain ⟨d,z,_s4,_hs3,hd,hz,hy3,hv3,_tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
  omega

private theorem growing_ten_three_four_zero_fifth_bound
    (F : Nat) (s : List Nat)
    (h : OverflowTail [3,4,0,F] s 9 0 1) : F ≤ 10 := by
  obtain ⟨a,p,s1,_hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  have hp1 : p = 1 := by
    simp only [SevenColumn.carry] at hy0
    omega
  obtain ⟨next,hnext,hreverse⟩ := tail0.outer_carry
  have ha13 : a = 13 := by
    simp only [hp1,SevenColumn.carry,SevenColumn.lowDigit] at hv0 hreverse
    omega
  rw [ha13,hp1] at tail0
  change OverflowTail [4,0,F] s1 13 1 1 at tail0
  obtain ⟨b,z,s2,_hs1,hb,hz,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨r,hr,hreverseB⟩ := tail1.outer_carry
  obtain ⟨hb9,hblow,_hz1⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_equal_balance
      4 1 b z r (by decide) hb hz hr hy1 hv1 hreverseB
  rw [hblow,hb9] at tail1
  change OverflowTail [0,F] s2 (9*z) z z at tail1
  obtain ⟨c,w,s3,_hs2,hc,hw,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨nextC,hnextC,hreverseC⟩ := tail2.outer_carry
  obtain ⟨hc9,hclow,hwz⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_equal_balance
      0 z c w nextC hz hc hw hnextC
      (by simpa only [Nat.zero_add] using hy2)
      (by simpa only [Nat.zero_add] using hv2) hreverseC
  have hwEq : w = z := by
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hwEq] at hc9 hclow tail2
  rw [hclow,hc9] at tail2
  change OverflowTail [F] s3 (9*z) z z at tail2
  obtain ⟨d,n,_s4,_hs3,_hd,hn,hy3,hv3,_tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  rcases (show z = 0 ∨ z = 1 by omega) with hz0 | hz1
  · have hn10 : n < 10 := by omega
    simp only [hz0,Nat.mul_zero,SevenColumn.lowDigit,Nat.add_zero,
      Nat.zero_add,Nat.mod_eq_of_lt hn10] at hv3
    omega
  · have hn1 : n = 1 := by
      simp only [hz1,Nat.mul_one,SevenColumn.carry] at hy3
      omega
    simp only [hz1,hn1,Nat.mul_one,SevenColumn.lowDigit] at hv3
    omega

theorem actual_ten_three_four_zero_fifth_bound
    (t L F : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,4,0,F]) :
    F ≤ 10 := by
  have ht :=
    Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
      t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change ∀ i, i < L → nextColumns q K i = columnSum d L i at hcols
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip : wordPrefix (nextColumns q K) 5 = [10,3,4,0,F] := by
    calc
      wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4] =
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,
            columnSum d L 3,columnSum d L 4]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega)]
      _ = [10,3,4,0,F] := hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hip4 := congrArg (fun s : List Nat => s.take 4) hip
    change wordPrefix (nextColumns q K) 4 = [10,3,4,0] at hip4
    have relation :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
        q K 4 [10,3,4,0] ha (by omega) ho hip4
    exact False.elim (nongrowing_ten_three_four_zero_false _ relation)
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have frame :=
      Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
        10 [3,4,0,F] q K ha (by change 5 ≤ K; exact hK) ho1 hip
    have tail := frame.2
    change OverflowTail [3,4,0,F] (segment q 1 4) 9 0 1 at tail
    exact growing_ten_three_four_zero_fifth_bound F _ tail

#print axioms actual_ten_three_four_zero_fifth_bound

end Actual196TenThreeFourZeroFifthRestriction
