import Lean
import P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext

/-! SOURCE_ONLY_UNCOMPILED.
Exclude the retained actual [16,7,0] arm at its supplied own width at least five.
The SAME nongrowing ancestry is [8,3,10], [4,1,15], [2,0,17], [1,0,8].
The last row is excluded by the existing accepted actual_one_zero_small_impossible
theorem, including its derived positive clock and its own width guard.
Both [16,16,0] and [16,16,9] alternatives are retained by the final consumer.
No current fourth-column, clock, or additional-history premise is imposed.
Two literal private helpers are attributed accepted copies with zero new credit;
the old non-nine inverse, zero-port and growing-bound APIs are used directly.
No native/checker execution, query, enumeration, proof replay or restoration
is represented by this source.
-/
namespace Direct196Overflow.BSixteenSevenZero
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction (growing_output_bounds)
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons overflow_uncons prefix_three image_three nongrowing_prefix
   short_forward_nongrowing actual_width_four_positive
   forward_head_gt_ten_nongrowing)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "acceptedZeroZeroPorts" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext
    `Actual196TwoFourteenOuterOneZero.zero_zero_ports))

private theorem actual_nongrowing_relation
    (t L u v w : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [u,v,w])
    (hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [u,v,w] →
      DecimalDigits.carry q K = 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [u,v,w] (wordPrefix (columnSum e K) 3) 0 0 := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [u,v,w] ha hK ho hip
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hno⟩

private theorem first_growing_below
    (v w : Nat) (p s : List Nat) (hsmall : w+1 < v)
    (h : OverflowTail (w :: p) s (v+9) 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds v 1 w a z (by decide) hz hy hv
  omega

private theorem below_second_mode
    (v w x : Nat) (positive : 1≤v) (bound : v≤9) (below : w+1<v)
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (fit : 3≤K)
    (image : wordPrefix (nextColumns q K) 3=[v,w,x]) :
    carry q K=0 := by
  exact short_forward_nongrowing v [w,x] positive bound
    (fun s h => first_growing_below v w [x] s below h)
    q K ad (by change 3≤K; exact fit) image

private theorem zero_high_one_source
    (C z : Nat) (_hC : C<19) (hz : z<2)
    (reverse : SevenColumn.carry C z=1)
    (emission : 0=lowDigit C 0+lowDigit C z) : C=10 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at reverse emission
  have remZero : C%10=0 := by omega
  have division := Nat.mod_add_div C 10
  rcases (show C/10=0 ∨ C/10=1 by omega) with quotientZero | quotientOne
  · have Czero : C=0 := by omega
    rw [Czero] at reverse
    simp only [Nat.zero_add] at reverse
    omega
  · omega

private theorem two_zero_seventeen_source
    (s : List Nat) (h : NoOverflow [2,0,17] s 0 0) :
    s=[1,0,8] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨af,xf,lowA⟩ := nongrowing_inverse_unique 2 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have A1 : A=1 := by simpa using af
  have x0 : x=0 := by simpa using xf
  rw [lowA,x0] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨B0,y0,lowB⟩ :=
    acceptedZeroZeroPorts B y hB hy hy1 hv1
  rw [lowB,y0] at tail1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨cf,_zf,_lowC⟩ := nongrowing_inverse_unique 17 C 0 0 z
    (by decide) (by decide) (by decide) hC (by decide) hz hy2 hv2
  have C8 : C=8 := by simpa using cf
  cases tail2
  rw [hs0,hs1,hs2,A1,B0,C8]

private theorem four_one_fifteen_source
    (s : List Nat) (h : NoOverflow [4,1,15] s 0 0) :
    s=[2,0,17] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨af,xf,lowA⟩ := nongrowing_inverse_unique 4 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have A2 : A=2 := by simpa using af
  have x0 : x=0 := by simpa using xf
  rw [lowA,x0] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨bf,yf,lowB⟩ := nongrowing_inverse_unique 1 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have B0 : B=0 := by simpa using bf
  have y1 : y=1 := by simpa using yf
  rw [lowB,y1] at tail1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨cf,_zf,_lowC⟩ := nongrowing_inverse_unique 15 C 0 1 z
    (by decide) (by decide) (by decide) hC (by decide) hz hy2 hv2
  have C17 : C=17 := by simpa using cf
  cases tail2
  rw [hs0,hs1,hs2,A2,B0,C17]

private theorem eight_three_ten_source
    (s : List Nat) (h : NoOverflow [8,3,10] s 0 0) :
    s=[4,1,15] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨af,xf,lowA⟩ := nongrowing_inverse_unique 8 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have A4 : A=4 := by simpa using af
  have x0 : x=0 := by simpa using xf
  rw [lowA,x0] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨bf,yf,lowB⟩ := nongrowing_inverse_unique 3 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have B1 : B=1 := by simpa using bf
  have y1 : y=1 := by simpa using yf
  rw [lowB,y1] at tail1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨cf,_zf,_lowC⟩ := nongrowing_inverse_unique 10 C 0 1 z
    (by decide) (by decide) (by decide) hC (by decide) hz hy2 hv2
  have C15 : C=15 := by simpa using cf
  cases tail2
  rw [hs0,hs1,hs2,A4,B1,C15]

private theorem sixteen_seven_zero_source
    (s : List Nat) (h : NoOverflow [16,7,0] s 0 0) :
    s=[8,3,10] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨af,xf,lowA⟩ := nongrowing_inverse_unique 16 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have A8 : A=8 := by simpa using af
  have x0 : x=0 := by simpa using xf
  rw [lowA,x0] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨bf,yf,lowB⟩ := nongrowing_inverse_unique 7 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have B3 : B=3 := by simpa using bf
  have y1 : y=1 := by simpa using yf
  rw [lowB,y1] at tail1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have C10 : C=10 := zero_high_one_source C z hC hz hy2 hv2
  cases tail2
  rw [hs0,hs1,hs2,A8,B3,C10]

/-- The final nongrowing ancestor is the SAME actual [1,0,8] row.
The accepted head-one obstruction is applied directly with its own guards. -/
theorem actual_two_zero_seventeen_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[2,0,17]) : False := by
  obtain ⟨e,K,canK,Kn,_nextK,_mapK,_zero,ng⟩ :=
    actual_nongrowing_relation t n 2 0 17 d (by omega) can head
      (below_second_mode 2 0 17 (by decide) (by decide) (by decide))
  have source := two_zero_seventeen_source _ ng
  have clock := actual_width_four_positive (t-1) K e (by omega) canK
  exact Actual196TwoFourteenOuterOneZero.actual_one_zero_small_impossible
    (t-1) K 8 e clock (by omega) (by decide) canK source

/-- No fourth-column assumption is used to force the SAME nongrowing
[2,0,17] predecessor. -/
theorem actual_four_one_fifteen_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[4,1,15]) : False := by
  obtain ⟨e,K,canK,Kn,_nextK,_mapK,_zero,ng⟩ :=
    actual_nongrowing_relation t n 4 1 15 d (by omega) can head
      (below_second_mode 4 1 15 (by decide) (by decide) (by decide))
  have source := four_one_fifteen_source _ ng
  exact actual_two_zero_seventeen_impossible (t-1) K e (by omega) canK source

/-- The original growing lower bound rules out mode one for [8,3].
The actual nongrowing source is [4,1,15]. -/
theorem actual_eight_three_ten_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[8,3,10]) : False := by
  obtain ⟨e,K,canK,Kn,_nextK,_mapK,_zero,ng⟩ :=
    actual_nongrowing_relation t n 8 3 10 d (by omega) can head
      (below_second_mode 8 3 10 (by decide) (by decide) (by decide))
  have source := eight_three_ten_source _ ng
  exact actual_four_one_fifteen_impossible (t-1) K e (by omega) canK source

/-- Exclude the low second-source arm of the retained [7,14,7] return.
Every predecessor is actual at its original clock and unchanged own width. -/
theorem actual_sixteen_seven_zero_impossible
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[16,7,0]) : False := by
  have mode : ∀ q K, Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[16,7,0] → carry q K=0 := by
    intro q K ad _fit image
    have first : nextColumns q K 0=16 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨e,K,canK,Kn,_nextK,_mapK,_zero,ng⟩ :=
    actual_nongrowing_relation t n 16 7 0 d (by omega) can head mode
  have source := sixteen_seven_zero_source _ ng
  exact actual_eight_three_ten_impossible (t-1) K e (by omega) canK source

/-- A direct SAME-row consumer for the three retained oldest heads.
It keeps the two high-second alternatives and imposes no fourth premise. -/
theorem actual_sixteen_seven_family_first_bit_one
    (t n u v : Nat) (d : Nat → Nat) (room : 5≤n)
    (ubit : u<2) (order : v≤u)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[16,7+9*u,9*v]) : u=1 := by
  by_cases one : u=1
  · exact one
  have u0 : u=0 := by omega
  have v0 : v=0 := by omega
  have bad : wordPrefix (columnSum d n) 3=[16,7,0] := by
    simpa only [u0,v0,Nat.mul_zero,Nat.add_zero] using head
  exact False.elim (actual_sixteen_seven_zero_impossible t n d room can bad)

#print axioms Direct196Overflow.BSixteenSevenZero.actual_two_zero_seventeen_impossible
#print axioms Direct196Overflow.BSixteenSevenZero.actual_four_one_fifteen_impossible
#print axioms Direct196Overflow.BSixteenSevenZero.actual_eight_three_ten_impossible
#print axioms Direct196Overflow.BSixteenSevenZero.actual_sixteen_seven_zero_impossible
#print axioms Direct196Overflow.BSixteenSevenZero.actual_sixteen_seven_family_first_bit_one

end Direct196Overflow.BSixteenSevenZero
