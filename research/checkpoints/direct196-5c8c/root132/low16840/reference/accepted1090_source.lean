import P196.Actual196TwoFourteenPZeroAOneTenNineOne

/-!
A generic incoming-mode restriction for the retained fixed-fifth ancestry.
The old exact [1,6,2] and three-twelve-small obstructions are reused.
The [5,4,10] prefix is now excluded without a fourth-column restriction;
consequently actual [10,9,0] must use its SAME growing predecessor.
No original-time hypothesis is added. Root owns all native execution.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem actual_nongrowing_three_relation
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
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (Actual196FourteenSourceEighteenZeroReturn.image_three q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 3 [u,v,w] ha hK ho hip
  exact ⟨e,K,he,hKL,hw,hcols,ho,hno⟩

private theorem growing_three_frame
    (v a b : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 3 = [v,a,b]) :
    q 0 = v+9 ∧
      OverflowTail [a,b] (segment q 1 2) (v+9) 1 1 := by
  have htail := actual_overflowTail q K 1 2 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 2) (segment q 1 2)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = v+9 := by
    simpa only [overflowFirst,if_pos hv9] using heq.symm
  have hport : SevenColumn.carry (v+9) 0 = 1 := by
    simp only [SevenColumn.carry]
    omega
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 2 = [a,b] at hrest
  rw [hrest,hzero,hport] at htail
  exact ⟨hzero,htail⟩

private theorem two_twelve_four_source
    (s : List Nat) (h : NoOverflow [2,12,4] s 0 0) :
    s = [1,6,2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 12 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by simpa using he1
  have hp1 : z1 = 0 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2⟩ := nongrowing_inverse_unique 4 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 2 := by simpa using he2
  have hp2 : z2 = 0 := by simpa using hzp2
  rw [hl2,hp2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem five_four_ten_source
    (s : List Nat) (h : NoOverflow [5,4,10] s 0 0) :
    s = [2,12,4] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using he0
  have hp0 : z0 = 1 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using he1
  have hp1 : z1 = 0 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2⟩ := nongrowing_inverse_unique 10 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 4 := by simpa using he2
  have hp2 : z2 = 1 := by simpa using hzp2
  rw [hl2,hp2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem seven_four_ten_source
    (s : List Nat) (h : NoOverflow [7,4,10] s 0 0) :
    s = [3,12,4] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using he0
  have hp0 : z0 = 1 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using he1
  have hp1 : z1 = 0 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2⟩ := nongrowing_inverse_unique 10 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 4 := by simpa using he2
  have hp2 : z2 = 1 := by simpa using hzp2
  rw [hl2,hp2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem fourteen_nine_zero_source
    (s : List Nat) (h : NoOverflow [14,9,0] s 0 0) :
    s = [7,4,10] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hp1,hl1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  change (a2+z2)/10 = 1 at hy2
  change 0 = a2%10+(a2+z2)%10 at hv2
  have hdiv2 := Nat.mod_add_div a2 10
  have hdivz2 := Nat.mod_add_div (a2+z2) 10
  have h2 : a2 = 10 := by omega
  have hp2 : z2 = 0 := by omega
  have hl2 : SevenColumn.carry a2 0 = 1 := by rw [h2]; decide
  rw [hl2,hp2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem ten_nine_zero_source
    (s : List Nat) (h : NoOverflow [10,9,0] s 0 0) :
    s = [5,4,10] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hp1,hl1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  change (a2+z2)/10 = 1 at hy2
  change 0 = a2%10+(a2+z2)%10 at hv2
  have hdiv2 := Nat.mod_add_div a2 10
  have hdivz2 := Nat.mod_add_div (a2+z2) 10
  have h2 : a2 = 10 := by omega
  have hp2 : z2 = 0 := by omega
  have hl2 : SevenColumn.carry a2 0 = 1 := by rw [h2]; decide
  rw [hl2,hp2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]
private theorem five_four_ten_growing_source
    (s : List Nat) (h : OverflowTail [4,10] s 14 1 1) :
    s = [9,0] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  have hdivA := Nat.mod_add_div (A+1) 10
  change 4 = (A+1)%10+(14+p)%10 at hv0
  have hp0 : p = 0 := by omega
  have hA9 : A = 9 := by omega
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  change (A+q)/10 = p at hy1
  have hq0 : q = 0 := by omega
  rw [hA9,hq0] at hv1
  change 10 = (B+1)%10+9 at hv1
  obtain ⟨z,hz,hy2⟩ := tail1.outer_carry
  change (B+z)/10 = q at hy2
  have hdivB := Nat.mod_add_div (B+1) 10
  have hB0 : B = 0 := by omega
  cases tail1
  rw [hs0,hs1,hA9,hB0]

theorem actual_five_family_two_twelve_four_prefix_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,12,4]) : False := by
  have hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [2,12,4] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    apply short_forward_nongrowing 2 [12,4] (by decide) (by decide)
      (q := q) (K := K) (ha := ha) (hK := by change 3 ≤ K; exact hK)
      (hp := hip)
    intro s h
    obtain ⟨A,z,_s1,_hs,_hA,hz,_hy,hv,_tail⟩ := overflow_uncons h
    change 12 = (A+1)%10+(11+z)%10 at hv
    omega
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_three_relation t L 2 12 4 d hL hd hp hmode
  have hs := two_twelve_four_source _ hno
  exact Actual196TwoFourteenPZeroAOne.actual_one_six_two_impossible
    (t-1) K e (by omega) he hs

theorem actual_five_family_seven_four_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,4,10]) : False := by
  have hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [7,4,10] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 7 [4,10] (by decide) (by decide)
      (Actual196FourteenSourceNineReturnSlice.seven_four_growing_impossible 10)
      q K ha (by change 3 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_three_relation t L 7 4 10 d hL hd hp hmode
  have hs := seven_four_ten_source _ hno
  exact Actual196FourteenSourceNineReturnSlice.actual_three_twelve_small_impossible
    (t-1) K 4 e (by omega) (by decide) he hs

theorem actual_five_family_fourteen_nine_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,9,0]) : False := by
  have hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [14,9,0] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun s : List Nat => s.headD 0) hip
    change nextColumns q K 0 = 14 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_three_relation t L 14 9 0 d hL hd hp hmode
  have hs := fourteen_nine_zero_source _ hno
  exact actual_five_family_seven_four_ten_impossible (t-1) K e (by omega) he hs

theorem actual_five_family_five_four_ten_prefix_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,4,10]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hno := nongrowing_prefix q K 3 [5,4,10] ha (by omega) ho hip
    have hs := five_four_ten_source _ hno
    exact actual_five_family_two_twelve_four_prefix_impossible
      (t-1) K e hK he hs
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨h0,htail⟩ := growing_three_frame 5 4 10 (by decide) (by decide)
      q K ha (by omega) ho1 hip
    have hs := five_four_ten_growing_source _ htail
    have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
    have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
    change q 1 = 9 at h1
    change q 2 = 0 at h2
    have hzero : q 0 = 14 := by simpa using h0
    have hsource : wordPrefix q 3 = [14,9,0] := by
      rw [prefix_three,hzero,h1,h2]
    exact actual_five_family_fourteen_nine_zero_impossible
      (t-1) K e hK he hsource

theorem actual_five_family_ten_nine_zero_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [10,9,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho1 : DecimalDigits.carry q K = 1 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    by_cases ho : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,ho] using hw
      have hno := nongrowing_prefix q K 3 [10,9,0] ha (by omega) ho hip
      have hs := ten_nine_zero_source _ hno
      exact False.elim (actual_five_family_five_four_ten_prefix_impossible
        (t-1) K e (by omega) he hs)
    · omega
  have hKL : K+1 = L := by simpa [nextWidth,ho1] using hw
  exact ⟨e,K,he,hw,hcols,ho1,hKL⟩

#print axioms actual_five_family_two_twelve_four_prefix_impossible
#print axioms actual_five_family_seven_four_ten_impossible
#print axioms actual_five_family_fourteen_nine_zero_impossible
#print axioms actual_five_family_five_four_ten_prefix_impossible
#print axioms actual_five_family_ten_nine_zero_growing_predecessor

end Actual196TwoFourteenOuterOneZero
