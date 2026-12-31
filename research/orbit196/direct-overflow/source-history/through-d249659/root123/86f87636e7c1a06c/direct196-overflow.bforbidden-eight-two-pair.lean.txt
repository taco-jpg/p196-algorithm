import P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext

/-! SOURCE_ONLY_UNCOMPILED. Unrestricted actual eight-two and sixteen-four pair exclusions.
The structural three-cell view and small-second mode are attributed utility
copies from e024e5eb, with the latter made private. Established inverse and
actual head-one obstructions are consumed directly. No third/fourth is fixed.
-/
namespace Direct196Overflow.BForbiddenEightTwoPair
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
  (actual_width_four_positive prefix_two short_forward_nongrowing
   forward_head_gt_ten_nongrowing)
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons overflow_uncons prefix_three image_three nongrowing_prefix)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem nongrowing_three_view
    (u v w : Nat) (s : List Nat) (h : NoOverflow [u,v,w] s 0 0) :
    ∃ A B C x y z, s = [A,B,C] ∧
      A < 19 ∧ B < 19 ∧ C < 19 ∧ x < 2 ∧ y < 2 ∧ z < 2 ∧
      SevenColumn.carry A x = 0 ∧ u = lowDigit A 0 + lowDigit A x ∧
      SevenColumn.carry B y = x ∧
      v = lowDigit B (SevenColumn.carry A 0) + lowDigit B y ∧
      SevenColumn.carry C z = y ∧
      w = lowDigit C (SevenColumn.carry B (SevenColumn.carry A 0)) +
        lowDigit C z := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  cases tail2
  exact ⟨A,B,C,x,y,z,by rw [hs0,hs1,hs2],hA,hB,hC,hx,hy,hz,
    hy0,hv0,hy1,hv1,hy2,hv2⟩

private theorem small_second_three_mode
    (u v w : Nat) (hu : 1 ≤ u) (hu9 : u ≤ 9) (hv : v+1 < u)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 3 ≤ K)
    (hp : wordPrefix (nextColumns q K) 3 = [u,v,w]) :
    DecimalDigits.carry q K = 0 := by
  have hdead : ∀ s, OverflowTail [v,w] s (u+9) 1 1 → False := by
    intro s h
    obtain ⟨A,z,_s,_hs,_hA,hz,_hy,he,_rest⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at he
    omega
  exact short_forward_nongrowing u [v,w] hu hu9 hdead q K ha
    (by change 3 ≤ K; exact hK) hp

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

private theorem even_pair_source_bounded
    (u v w : Nat) (s : List Nat)
    (hu : 1≤u) (hu17 : u≤17) (hu9 : u≠9) (hueven : u%2=0)
    (hv : 1≤v) (hv17 : v≤17) (hv9 : v≠9) (hveven : v%2=0)
    (h : NoOverflow [u,v,w] s 0 0) :
    ∃ C, C≤9 ∧ s=[u/2,v/2,C] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,_hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,_hv2⟩ :=
    nongrowing_three_view u v w s h
  obtain ⟨hfirst,hxzero,hlowA⟩ := nongrowing_inverse_unique u A 0 0 x
    hu hu17 hu9 hA (by decide) hx hy0 hv0
  have hAform : A=u/2 := by simpa using hfirst
  have hx0 : x=0 := by simpa only [Nat.sub_zero,hueven] using hxzero
  rw [hx0] at hy1
  rw [hlowA] at hv1
  obtain ⟨hsecond,hyzero,_hlowB⟩ := nongrowing_inverse_unique v B 0 0 y
    hv hv17 hv9 hB (by decide) hy hy1 hv1
  have hBform : B=v/2 := by simpa using hsecond
  have hy0 : y=0 := by simpa only [Nat.sub_zero,hveven] using hyzero
  have bound : C≤9 := by
    rw [hy0] at hy2
    simp only [SevenColumn.carry] at hy2
    omega
  exact ⟨C,bound,by simpa only [hAform,hBform] using hs⟩

private theorem four_one_small_source
    (v : Nat) (hv : v≤9) (s : List Nat)
    (h : NoOverflow [4,1,v] s 0 0) :
    ∃ C, C≤14 ∧ s=[2,0,C] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 4 1 v s h
  obtain ⟨hfirst,hxzero,hlowA⟩ := nongrowing_inverse_unique 4 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hA2 : A=2 := by simpa using hfirst
  have hx0 : x=0 := by simpa using hxzero
  rw [hx0] at hy1
  rw [hlowA] at hv1
  obtain ⟨hsecond,hyone,hlowB⟩ := nongrowing_inverse_unique 1 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have hB0 : B=0 := by simpa using hsecond
  have hy1 : y=1 := by simpa using hyone
  rw [hlowA,hlowB] at hv2
  rw [hy1] at hy2
  have bound : C≤14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy2 hv2
    omega
  exact ⟨C,bound,by simpa only [hA2,hB0] using hs⟩

private theorem two_zero_small_source
    (v : Nat) (hv : v≤14) (s : List Nat)
    (h : NoOverflow [2,0,v] s 0 0) :
    ∃ C, C≤7 ∧ s=[1,0,C] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 2 0 v s h
  obtain ⟨hfirst,hxzero,hlowA⟩ := nongrowing_inverse_unique 2 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hA1 : A=1 := by simpa using hfirst
  have hx0 : x=0 := by simpa using hxzero
  rw [hx0] at hy1
  rw [hlowA] at hv1
  have second : B=0 ∧ y=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy1 hv1
    omega
  obtain ⟨hB0,hy0⟩ := second
  rw [hlowA,hB0] at hv2
  rw [hy0] at hy2
  have bound : C≤7 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,Nat.zero_div] at hy2 hv2
    omega
  exact ⟨C,bound,by simpa only [hA1,hB0] using hs⟩

/-- Every later column is free. Three actual nongrowing steps reach the
already established head-one obstruction on the same selected final row. -/
theorem actual_eight_two_impossible
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 2=[8,2]) : False := by
  have h0 : columnSum d n 0=8 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have head3 : wordPrefix (columnSum d n) 3=[8,2,columnSum d n 2] := by
    rw [prefix_three,h0,h1]
  obtain ⟨r,R,canR,Rn,_nextR,_mapR,_zeroR,ngR⟩ :=
    actual_nongrowing_relation t n 8 2 (columnSum d n 2) d room can head3
      (small_second_three_mode 8 2 (columnSum d n 2) (by decide) (by decide) (by decide))
  obtain ⟨x,xbound,headR⟩ := even_pair_source_bounded 8 2 (columnSum d n 2) _
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ngR
  change wordPrefix (columnSum r R) 3=[4,1,x] at headR
  obtain ⟨e,K,canK,KR,_nextK,_mapK,_zeroK,ngK⟩ :=
    actual_nongrowing_relation (t-1) R 4 1 x r (by omega) canR headR
      (small_second_three_mode 4 1 x (by decide) (by decide) (by decide))
  obtain ⟨y,ybound,headK⟩ := four_one_small_source x xbound _ ngK
  obtain ⟨g,H,canH,HK,_nextH,_mapH,_zeroH,ngH⟩ :=
    actual_nongrowing_relation ((t-1)-1) K 2 0 y e (by omega) canK headK
      (small_second_three_mode 2 0 y (by decide) (by decide) (by decide))
  obtain ⟨z,zbound,headH⟩ := two_zero_small_source y ybound _ ngH
  have clock := actual_width_four_positive (((t-1)-1)-1) H g (by omega) canH
  exact Actual196TwoFourteenOuterOneZero.actual_one_zero_small_impossible
    (((t-1)-1)-1) H z g clock (by omega) (by omega) canH headH

/-- The unrestricted sixteen-four pair has the excluded eight-two actual predecessor. -/
theorem actual_sixteen_four_impossible
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 2=[16,4]) : False := by
  have h0 : columnSum d n 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have head3 : wordPrefix (columnSum d n) 3=[16,4,columnSum d n 2] := by
    rw [prefix_three,h0,h1]
  have mode : ∀ q K, Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[16,4,columnSum d n 2] →
      DecimalDigits.carry q K=0 := by
    intro q K ad _width image
    have first : nextColumns q K 0=16 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨r,R,canR,Rn,_nextR,_mapR,_zeroR,ngR⟩ :=
    actual_nongrowing_relation t n 16 4 (columnSum d n 2) d room can head3 mode
  obtain ⟨x,_xbound,headR⟩ := even_pair_source_bounded 16 4 (columnSum d n 2) _
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ngR
  have r0 : columnSum r R 0=8 := congrArg (fun xs : List Nat => xs.getD 0 0) headR
  have r1 : columnSum r R 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) headR
  have pair : wordPrefix (columnSum r R) 2=[8,2] := by rw [prefix_two,r0,r1]
  exact actual_eight_two_impossible (t-1) R r (by omega) canR pair

/-- A direct consumer for the surviving f=1 ancestry, with no fourth-column premise. -/
theorem actual_sixteen_family_first_bit_one
    (t n a v : Nat) (d : Nat → Nat) (room : 4≤n) (abit : a<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[16,4+9*a,v]) : a=1 := by
  by_cases one : a=1
  · exact one
  have zero : a=0 := by omega
  have h0 : columnSum d n 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1=4+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have pair : wordPrefix (columnSum d n) 2=[16,4] := by
    rw [prefix_two,h0,h1,zero]
  exact False.elim (actual_sixteen_four_impossible t n d room can pair)

#print axioms Direct196Overflow.BForbiddenEightTwoPair.actual_eight_two_impossible
#print axioms Direct196Overflow.BForbiddenEightTwoPair.actual_sixteen_four_impossible
#print axioms Direct196Overflow.BForbiddenEightTwoPair.actual_sixteen_family_first_bit_one

end Direct196Overflow.BForbiddenEightTwoPair
