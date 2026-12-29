import P196.Actual196NineNineThirteenFifthObstruction

/-!
The same five-column Q family in the FinalF zero arm has only a=0, b=1.
The one-eight/one-nine small obstructions and the two five-column projections
are exact copies from accepted providers, attributed below with zero new credit.
No actual-time assumption is added. All fifth alternatives and later bits remain.
This source has not entered a native gate.
-/
namespace Actual196FiveFamilyFinalFZeroQBits

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/- Attributed exact private declaration copy from Actual196NineNineThirteenFifthObstruction.one_nine_small_growing_impossible;
   accepted source cf54f55ccdc45f2504d172ef4596e1b28e4e1b52; zero new mathematical credit. -/
private theorem one_nine_small_growing_impossible
    (u : Nat) (hu : u ≤ 6) (s : List Nat)
    (h : OverflowTail [9,u] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨haeq,hlow⟩ := growing_source_balance 1 8 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,haeq] at hv2
  rw [haeq] at hy2
  have hbound := growing_output_bounds 8 z u b w hz hw hy2 hv2
  omega

/- Attributed exact private declaration copy from Actual196NineNineThirteenFifthObstruction.actual_one_nine_small_impossible;
   accepted source cf54f55ccdc45f2504d172ef4596e1b28e4e1b52; zero new mathematical credit. -/
private theorem actual_one_nine_small_impossible
    (t L u : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hu : u ≤ 6)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,9,u]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hzero := short_forward_nongrowing 1 [9,u] (by decide) (by decide)
    (one_nine_small_growing_impossible u hu) q K ha
    (by change 3 ≤ K; omega) hip
  omega

/- Attributed exact private declaration copy from Actual196FourteenETinyFifthObstruction.one_eight_small_growing_impossible;
   accepted source f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5; zero new mathematical credit. -/
private theorem one_eight_small_growing_impossible
    (u : Nat) (hu : u ≤ 5) (s : List Nat)
    (h : OverflowTail [8,u] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨haeq,hlow⟩ := growing_source_balance 1 7 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,haeq] at hv2
  rw [haeq] at hy2
  have hbound := growing_output_bounds 7 z u b w hz hw hy2 hv2
  omega

/- Attributed exact private declaration copy from Actual196FourteenETinyFifthObstruction.actual_one_eight_small_impossible;
   accepted source f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5; zero new mathematical credit. -/
private theorem actual_one_eight_small_impossible
    (t L u : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hu : u ≤ 5)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,8,u]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hzero := short_forward_nongrowing 1 [8,u] (by decide) (by decide)
    (one_eight_small_growing_impossible u hu) q K ha
    (by change 3 ≤ K; omega) hip
  omega

/- Attributed exact private declaration copy from Actual196FourteenETinyFifthObstruction.prefix_five;
   accepted source f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5; zero new mathematical credit. -/
private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

/- Attributed exact private declaration copy from Actual196FourteenETinyFifthObstruction.image_five;
   accepted source f64db85e9ccb1ce6b80c46fd1117dde7f3168ce5; zero new mathematical credit. -/
private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem eleven_fourteen_three_nongrowing_source
    (src : List Nat) (h : NoOverflow [11,14,3] src 0 0) :
    src = [5,17,1] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 5 ∧ z0 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 5 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 17 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 17 0 = 1 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 1 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  cases tail2
  rw [hs0,hs1,hs2]

private theorem five_seventeen_one_nongrowing_source
    (src : List Nat) (h : NoOverflow [5,17,1] src 0 0) :
    src = [2,18,10] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 2 ∧ z0 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 18 ∧ z1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 18 0 = 1 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 10 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  cases tail2
  rw [hs0,hs1,hs2]

private theorem two_eighteen_ten_nongrowing_source
    (src : List Nat) (h : NoOverflow [2,18,10] src 0 0) :
    src = [1,9,5] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 1 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 1 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 9 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 9 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 5 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  cases tail2
  rw [hs0,hs1,hs2]

private theorem five_twelve_eleven_nongrowing_source
    (src : List Nat) (h : NoOverflow [5,12,11] src 0 0) :
    src = [2,16,5] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 2 ∧ z0 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 16 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 16 0 = 1 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 5 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  cases tail2
  rw [hs0,hs1,hs2]

private theorem two_sixteen_five_nongrowing_source
    (src : List Nat) (h : NoOverflow [2,16,5] src 0 0) :
    src = [1,8,2] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 1 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 1 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 8 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 8 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 2 ∧ z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  cases tail2
  rw [hs0,hs1,hs2]

private theorem actual_two_eighteen_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,18,10]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hip := (image_three q K L d (by omega) hmap).trans hp
  have hdead : ∀ src, OverflowTail [18,10] src 11 1 1 → False := by
    intro src h
    obtain ⟨a,z,_s,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at hv
    omega
  have ho := short_forward_nongrowing 2 [18,10] (by decide) (by decide)
    hdead q K ha (by change 3 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [2,18,10] ha (by omega) ho hip
  have hs := two_eighteen_ten_nongrowing_source _ hno
  exact actual_one_nine_small_impossible (t-1) K 5 e (by omega) (by decide) he hs

private theorem actual_five_seventeen_one_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,17,1]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hip := (image_three q K L d (by omega) hmap).trans hp
  have hdead : ∀ src, OverflowTail [17,1] src 14 1 1 → False := by
    intro src h
    obtain ⟨a,z,_s,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at hv
    omega
  have ho := short_forward_nongrowing 5 [17,1] (by decide) (by decide)
    hdead q K ha (by change 3 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [5,17,1] ha (by omega) ho hip
  have hs := five_seventeen_one_nongrowing_source _ hno
  exact actual_two_eighteen_ten_impossible (t-1) K e (by omega) he hs

theorem actual_eleven_fourteen_three_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [11,14,3]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hip := (image_three q K L d (by omega) hmap).trans hp
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
  change nextColumns q K 0 = 11 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [11,14,3] ha (by omega) ho hip
  have hs := eleven_fourteen_three_nongrowing_source _ hno
  exact actual_five_seventeen_one_impossible (t-1) K e (by omega) he hs

private theorem actual_two_sixteen_five_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,16,5]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hip := (image_three q K L d (by omega) hmap).trans hp
  have hdead : ∀ src, OverflowTail [16,5] src 11 1 1 → False := by
    intro src h
    obtain ⟨a,z,_s,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at hv
    omega
  have ho := short_forward_nongrowing 2 [16,5] (by decide) (by decide)
    hdead q K ha (by change 3 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [2,16,5] ha (by omega) ho hip
  have hs := two_sixteen_five_nongrowing_source _ hno
  exact actual_one_eight_small_impossible (t-1) K 2 e (by omega) (by decide) he hs

private theorem five_twelve_eleven_zero_four_growing_impossible
    (c X : Nat) (hc : c < 2) (hX : c = 1 → 11 ≤ X)
    (src : List Nat) (h : OverflowTail [12,11,4*c,X] src 14 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨r,hr,hrev⟩ := tail1.outer_carry
  obtain ⟨haeq,hlowa⟩ := growing_source_balance 5 7 1 a z r
    (by decide) (by decide) (by decide) ha hz hr hy hv hrev
  rw [hlowa,haeq] at tail1
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨hbeq,hlowb⟩ := growing_source_balance 7 4 z b w r2
    (by decide) (by decide) hz hb hw hr2 hy2 hv2 hrev2
  rw [hlowb,hbeq] at tail2
  obtain ⟨k,x,_s3,_hs3,hk,hx,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hc1 : c = 1 := by
    have hbound := (growing_output_bounds 4 w (4*c) k x hw hx hy3 hv3).1
    omega
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  have hkshape : k = 9*x ∧ x ≤ w ∧ SevenColumn.carry k w = x := by
    have hwcases : w = 0 ∨ w = 1 := by omega
    have hxcases : x = 0 ∨ x = 1 := by omega
    rcases hwcases with rfl | rfl <;> rcases hxcases with rfl | rfl <;>
      simp only [hc1,Nat.mul_one,Nat.mul_zero,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 hrev3 ⊢ <;> omega
  rw [hkshape.2.2,hkshape.1] at tail3
  obtain ⟨e,y,_s4,_hs4,_he,hybit,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  have hupper : X ≤ 10 := by
    have hxcases : x = 0 ∨ x = 1 := by omega
    rcases hxcases with rfl | rfl <;>
      simp only [Nat.mul_one,Nat.mul_zero,SevenColumn.carry,
        SevenColumn.lowDigit] at hy4 hv4 <;> omega
  have hlarge := hX hc1
  omega

theorem actual_five_twelve_eleven_zero_four_impossible
    (t L c X : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hc : c < 2) (hX : c = 1 → 11 ≤ X)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,12,11,4*c,X]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hmap).trans hp
  have ho := short_forward_nongrowing 5 [12,11,4*c,X] (by decide) (by decide)
    (five_twelve_eleven_zero_four_growing_impossible c X hc hX) q K ha
    (by change 5 ≤ K; omega) hip
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  change columnSum d L 0 = 5 at h0
  change columnSum d L 1 = 12 at h1
  change columnSum d L 2 = 11 at h2
  have hp3 : wordPrefix (columnSum d L) 3 = [5,12,11] := by
    rw [prefix_three,h0,h1,h2]
  have hi3 := (image_three q K L d (by omega) hmap).trans hp3
  have hno := nongrowing_prefix q K 3 [5,12,11] ha (by omega) ho hi3
  have hs := five_twelve_eleven_nongrowing_source _ hno
  exact actual_two_sixteen_five_impossible (t-1) K e (by omega) he hs

private theorem eleven_five_three_one_ten_nongrowing_source
    (c d E : Nat) (hc : c < 2) (_hd : d < 2)
    (hE : E = 4 ∨ E = 5 ∨ E = 7 ∨ E = 9)
    (src : List Nat)
    (h : NoOverflow [11,5,3,1+9*c,E-1+9*d] src 0 0) :
    ∃ X, src = [5,12,11,4*c,X] ∧ (c = 1 → 11 ≤ X) := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 5 ∧ z0 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 5 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 12 ∧ z1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 12 0 = 1 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 11 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 11 1 = 1 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 4*c ∧ z3 = c := by
    have hccases : c = 0 ∨ c = 1 := by omega
    rcases hccases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 ⊢ <;> omega
  have hl3 : SevenColumn.carry a3 1 = 0 := by
    rw [h3.1]
    simp only [SevenColumn.carry]
    omega
  rw [hl3,h3.2] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hDlow : 3 ≤ E-1+9*d := by
    rcases hE with rfl | rfl | rfl | rfl <;> omega
  have hDnine : E-1+9*d ≠ 9 := by
    rcases hE with rfl | rfl | rfl | rfl <;> omega
  have hX : c = 1 → 11 ≤ a4 := by
    intro hc1
    simp only [hc1,SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  refine ⟨a4,?_,hX⟩
  rw [hs0,hs1,hs2,hs3,hs4,h3.1]

theorem actual_eleven_five_three_first_bits
    (t L a b c d E : Nat) (digits : Nat → Nat)
    (hL : 6 ≤ L) (ha : a < 2) (hb : b < 2) (hc : c < 2) (hd : d < 2)
    (hE : E = 4 ∨ E = 5 ∨ E = 7 ∨ E = 9)
    (hcanon : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 =
      [11,5+9*a,3+9*b,1+9*c,E-1+9*d]) :
    a = 0 ∧ b = 1 := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  change columnSum digits L 0 = 11 at h0
  change columnSum digits L 1 = 5+9*a at h1
  change columnSum digits L 2 = 3+9*b at h2
  have hp3 : wordPrefix (columnSum digits L) 3 = [11,5+9*a,3+9*b] := by
    rw [prefix_three,h0,h1,h2]
  have ha0 : a = 0 := by
    by_cases ha0 : a = 0
    · exact ha0
    · have ha1 : a = 1 := by omega
      have hbcases : b = 0 ∨ b = 1 := by omega
      rcases hbcases with hb0 | hb1
      · have hbad : wordPrefix (columnSum digits L) 3 = [11,14,3] := by
          simpa only [ha1,hb0,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using hp3
        exact False.elim (actual_eleven_fourteen_three_impossible
          t L digits (by omega) hcanon hbad)
      · have hbad : wordPrefix (columnSum digits L) 3 = [11,5+9*a,12] := by
          simpa only [hb1,Nat.mul_one] using hp3
        have hx := Actual196NineNineThirteenFifthObstruction.actual_eleven_five_twelve_first_port_zero
          t L a digits (by omega) ha hcanon hbad
        omega
  have hb1 : b = 1 := by
    by_cases hb0 : b = 0
    · have hp0 : wordPrefix (columnSum digits L) 5 =
          [11,5,3,1+9*c,E-1+9*d] := by
        simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using hp
      have ht := actual_width_four_positive t L digits (by omega) hcanon
      obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L digits ht hcanon
      let q := columnSum e K
      have hq : Admissible K q := canonical_admissible _ _ _ he
      change nextWidth q K = L at hw
      have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
      have hip := (image_five q K L digits (by omega) hmap).trans hp0
      have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
      change nextColumns q K 0 = 11 at hhead
      have ho := forward_head_gt_ten_nongrowing q K hq (by omega)
      have hKL : K = L := by simpa [nextWidth,ho] using hw
      have hno := nongrowing_prefix q K 5 [11,5,3,1+9*c,E-1+9*d]
        hq (by omega) ho hip
      obtain ⟨X,hs,hX⟩ := eleven_five_three_one_ten_nongrowing_source c d E hc hd hE _ hno
      exact False.elim (actual_five_twelve_eleven_zero_four_impossible
        (t-1) K c X e (by omega) hc hX he hs)
    · omega
  exact ⟨ha0,hb1⟩

end Actual196FiveFamilyFinalFZeroQBits

#print axioms Actual196FiveFamilyFinalFZeroQBits.actual_eleven_fourteen_three_impossible
#print axioms Actual196FiveFamilyFinalFZeroQBits.actual_five_twelve_eleven_zero_four_impossible
#print axioms Actual196FiveFamilyFinalFZeroQBits.actual_eleven_five_three_first_bits
