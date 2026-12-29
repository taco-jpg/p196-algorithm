import P196.Actual196TwoFourteenPZeroAOneSixteenNine

/-!
Continue the SAME actual [10,9,1,7+9*r] leaf retained by SixteenNine.
Its nongrowing incoming mode is excluded through actual predecessors,
and its growing mode forces the ORIGINAL bit r=0. The SAME genuine
growing source is [9,9,11,5+9*z], with its full terminal carry relation.
No exclusion of that new family or of the original p=0 branch is claimed.

The one-six scalar argument specializes the public growing_source_balance
and growing_output_bounds interfaces, following the attributed pattern in
the checked OuterMiddleRows one_six_large_growing_impossible. The head-ten
frame follows ZeroReturnStructure.growing_four_frame with its missing
head-ten boundary treated explicitly. No inverse enumeration is used.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem one_six_small_growing_impossible
    (v : Nat) (hvsmall : v ≤ 3) (s : List Nat)
    (h : OverflowTail [6,v] s 10 1 1) : False := by
  obtain ⟨A,z,_s1,_hs,hA,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨B,w,_s2,_hs2,_hB,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨hsource,hlow⟩ := growing_source_balance 1 5 1 A z w
    (by decide) (by decide) (by decide) hA hz hw hy hv hy2
  rw [hlow,hsource] at hv2
  rw [hsource] at hy2
  have hbound := growing_output_bounds 5 z v B w hz hw hy2 hv2
  omega

theorem actual_one_six_two_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,6,2]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hw,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [6,2] (by decide) (by decide)
    (one_six_small_growing_impossible 2 (by decide)) q K ha
    (by change 3 ≤ K; omega) hip
  omega

theorem ten_nine_one_nongrowing_source
    (r : Nat) (hr : r < 2) (s : List Nat)
    (h : NoOverflow [10,9,1,7+9*r] s 0 0) :
    s = [5,4,10,13+4*r] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAe,hp0,hlo0⟩ := nongrowing_inverse_unique 10 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 5 := by simpa using hAe
  have hpz : p = 0 := by simpa using hp0
  rw [hlo0,hpz] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hq1,hlo1⟩ := nine_zero_ports B q hB hq hy1 hv1
  rw [hlo1,hq1] at tail1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCe,hz1,hlo2⟩ := nongrowing_inverse_unique 1 C 0 1 z
    (by decide) (by decide) (by decide) hC (by decide) hz hy2 hv2
  have h2 : C = 10 := by simpa using hCe
  have hzo : z = 1 := by simpa using hz1
  rw [hlo2,hzo] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDe,_hn,_hlo3⟩ := nongrowing_inverse_unique (7+9*r) D 1 1 n
    (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
  have h3 : D = 13+4*r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem five_four_ten_high_growing_impossible
    (w : Nat) (hwlarge : 11 ≤ w) (s : List Nat)
    (h : OverflowTail [4,10,w] s 14 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  have hdivA := Nat.mod_add_div (A+1) 10
  change 4 = (A+1)%10+(14+p)%10 at hv0
  have hp0 : p = 0 := by omega
  have hA9 : A = 9 := by omega
  obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  change (A+q)/10 = p at hy1
  have hq0 : q = 0 := by omega
  rw [hA9,hq0] at hv1
  change 10 = (B+1)%10+9 at hv1
  obtain ⟨C,z,_s3,_hs2,_hC,hz,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  change (B+z)/10 = q at hy2
  have hdivB := Nat.mod_add_div (B+1) 10
  have hB0 : B = 0 := by omega
  rw [hA9,hB0] at hv2
  have hv2' : w = C%10+z%10 := by
    simpa only [SevenColumn.carry,SevenColumn.lowDigit,Nat.zero_add,Nat.add_zero] using hv2
  omega

theorem five_four_ten_nongrowing_source
    (r : Nat) (hr : r < 2) (s : List Nat)
    (h : NoOverflow [5,4,10,13+4*r] s 0 0) :
    s = [2,12,4,16+2*r] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAe,hp1,hlo0⟩ := nongrowing_inverse_unique 5 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 2 := by simpa using hAe
  have hpo : p = 1 := by simpa using hp1
  rw [hlo0,hpo] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBe,hq0,hlo1⟩ := nongrowing_inverse_unique 4 B 0 1 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 12 := by simpa using hBe
  have hqz : q = 0 := by simpa using hq0
  rw [hlo1,hqz] at tail1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCe,hz1,hlo2⟩ := nongrowing_inverse_unique 10 C 1 0 z
    (by decide) (by decide) (by decide) hC (by decide) hz hy2 hv2
  have h2 : C = 4 := by simpa using hCe
  have hzo : z = 1 := by simpa using hz1
  rw [hlo2,hzo] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDe,_hn,_hlo3⟩ := nongrowing_inverse_unique (13+4*r) D 0 1 n
    (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
  have h3 : D = 16+2*r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem two_twelve_growing_impossible
    (p s : List Nat) (h : OverflowTail (12 :: p) s 11 1 1) : False := by
  obtain ⟨A,z,_s1,_hs,_hA,hz,_hy,hv,_tail⟩ := overflow_uncons h
  change 12 = (A+1)%10+(11+z)%10 at hv
  omega

theorem two_twelve_four_nongrowing_source
    (r : Nat) (_hr : r < 2) (s : List Nat)
    (h : NoOverflow [2,12,4,16+2*r] s 0 0) :
    s = [1,6,2,8+r] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAe,hp0,hlo0⟩ := nongrowing_inverse_unique 2 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 1 := by simpa using hAe
  have hpz : p = 0 := by simpa using hp0
  rw [hlo0,hpz] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBe,hq0,hlo1⟩ := nongrowing_inverse_unique 12 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 6 := by simpa using hBe
  have hqz : q = 0 := by simpa using hq0
  rw [hlo1,hqz] at tail1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCe,hz0,hlo2⟩ := nongrowing_inverse_unique 4 C 0 0 z
    (by decide) (by decide) (by decide) hC (by decide) hz hy2 hv2
  have h2 : C = 2 := by simpa using hCe
  have hzz : z = 0 := by simpa using hz0
  rw [hlo2,hzz] at tail2
  obtain ⟨D,n,_s4,hs3,_hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  change (D+n)/10 = 0 at hy3
  change 16+2*r = D%10+(D+n)%10 at hv3
  have hDn : D+n < 10 := by omega
  have hDlt : D < 10 := by omega
  rw [Nat.mod_eq_of_lt hDn,Nat.mod_eq_of_lt hDlt] at hv3
  have h3 : D = 8+r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_two_twelve_four_impossible
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,12,4,16+2*r]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [2,12,4,16+2*r] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    apply short_forward_nongrowing 2 [12,4,16+2*r] (by decide) (by decide)
      (q := q) (K := K) (ha := ha) (hK := by change 4 ≤ K; exact hK)
      (hp := hip)
    exact two_twelve_growing_impossible [4,16+2*r]
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 12 4 (16+2*r) d hL hd hp hmode
  have hs := two_twelve_four_nongrowing_source r hr _ hno
  have hthree := Actual196FourteenSourceNineReturnSlice.first_three_of_four
    (columnSum e K) 1 6 2 (8+r) hs
  exact actual_one_six_two_impossible (t-1) K e (by omega) he hthree

theorem actual_five_four_ten_impossible
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,4,10,13+4*r]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [5,4,10,13+4*r] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 5 [4,10,13+4*r] (by decide) (by decide)
      (five_four_ten_high_growing_impossible (13+4*r) (by omega)) q K ha
      (by change 4 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 5 4 10 (13+4*r) d hL hd hp hmode
  have hs := five_four_ten_nongrowing_source r hr _ hno
  exact actual_two_twelve_four_impossible (t-1) K r e (by omega) hr he hs

theorem actual_ten_nine_one_growing_predecessor
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,9,1,7+9*r]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,hz] using hw
      have hno := nongrowing_prefix q K 4 [10,9,1,7+9*r] ha hK hz hip
      have hs := ten_nine_one_nongrowing_source r hr _ hno
      exact False.elim (actual_five_four_ten_impossible (t-1) K r e
        (by omega) hr he hs)
    · omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  exact ⟨e,K,he,hKL,hw,hcols,ho⟩

private theorem ten_head_growing_four_frame
    (a b c : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [10,a,b,c]) :
    q 0 = 9 ∧ OverflowTail [a,b,c] (segment q 1 3) 9 0 1 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 10 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by have h := ha.2.2.1 0 ha.1; omega
  have hzero : q 0 = 9 := by
    change nextColumns q K 0 = 1+(q 0)%10 at hout
    have hdiv := Nat.mod_add_div (q 0) 10
    omega
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [a,b,c] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [a,b,c] (segment q 1 3) 9 0 1 at htail
  exact ⟨hzero,htail⟩

theorem ten_nine_one_growing_source
    (r : Nat) (hr : r < 2) (s : List Nat)
    (h : OverflowTail [9,1,7+9*r] s 9 0 1) :
    r = 0 ∧ ∃ z n, z < 2 ∧ n < 2 ∧ s = [9,11,5+9*z] ∧
      SevenColumn.carry (5+9*z) 1 = z ∧
      SevenColumn.carry (5+9*z) n = z := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  change (9+p)/10 = 1 at hy0
  have hp1 : p = 1 := by omega
  change 9 = A%10+(9+p)%10 at hv0
  have hdivA := Nat.mod_add_div A 10
  have hA9 : A = 9 := by omega
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  change (A+q)/10 = p at hy1
  have hq1 : q = 1 := by omega
  rw [hA9,hq1] at hv1
  change 1 = B%10 at hv1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := overflow_uncons tail1
  change (B+z)/10 = q at hy2
  have hdivB := Nat.mod_add_div B 10
  have hB11 : B = 11 := by omega
  have hy : SevenColumn.carry 11 z = 1 := by
    change (11+z)/10 = 1
    omega
  rw [hA9,hB11] at hv2
  change 7+9*r = lowDigit C 1 + lowDigit 11 z at hv2
  have hbound := growing_output_bounds 2 1 (7+9*r) C z (by decide) hz hy hv2
  have hr0 : r = 0 := by omega
  obtain ⟨n,hn,hterminal⟩ := tail2.outer_carry
  have hv7 : 2+5 = lowDigit C 1 + lowDigit 11 z := by simpa only [hr0] using hv2
  obtain ⟨hCeq,hClow⟩ := growing_source_balance 2 5 1 C z n
    (by decide) (by decide) (by decide) hC hz hn hy hv7 hterminal
  cases tail2
  refine ⟨hr0,z,n,hz,hn,?_,?_,?_⟩
  · rw [hs0,hs1,hs2,hA9,hB11,hCeq]
  · simpa only [hCeq] using hClow
  · simpa only [hCeq] using hterminal

theorem nine_nine_eleven_width_seven
    (q : Nat → Nat) (K z : Nat) (ha : Admissible K q)
    (hK : 4 ≤ K) (_hz : z < 2)
    (hp : wordPrefix q 4 = [9,9,11,5+9*z]) : 7 ≤ K := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = 9 at h0
  change q 1 = 9 at h1
  change q 2 = 11 at h2
  change q 3 = 5+9*z at h3
  by_cases hwide : 7 ≤ K
  · exact hwide
  · exfalso
    have hc : K = 4 ∨ K = 5 ∨ K = 6 := by omega
    rcases hc with hfour | hfive | hsix
    · have hsym := ha.2.2.2.1 0 (by omega)
      have he : q 0 = q 3 := by simpa only [hfour] using hsym
      omega
    · have hsym := ha.2.2.2.1 1 (by omega)
      have he : q 1 = q 3 := by simpa only [hfive] using hsym
      omega
    · have hsym := ha.2.2.2.1 2 (by omega)
      have he : q 2 = q 3 := by simpa only [hsix] using hsym
      omega

def TenNineOneGrowingHistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  r = 0 ∧ ∃ e K z n, Canonical (orbit 196 (t-1)) e K ∧
    K+1 = L ∧ 7 ≤ K ∧ z < 2 ∧ n < 2 ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧
    wordPrefix (columnSum e K) 4 = [9,9,11,5+9*z] ∧
    OverflowTail [9,1,7+9*r] (segment (columnSum e K) 1 3) 9 0 1 ∧
    SevenColumn.carry (5+9*z) 1 = z ∧
    SevenColumn.carry (5+9*z) n = z

theorem actual_ten_nine_one_growing_history
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,9,1,7+9*r]) :
    TenNineOneGrowingHistory t L r d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho⟩ :=
    actual_ten_nine_one_growing_predecessor t L r d hL hr hd hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨h0,htail⟩ := ten_head_growing_four_frame 9 1 (7+9*r) q K ha hK ho hip
  obtain ⟨hr0,z,n,hz,hn,hs,hlow,hterminal⟩ := ten_nine_one_growing_source r hr _ htail
  have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 2 0) hs
  change q 1 = 9 at h1
  change q 2 = 11 at h2
  change q 3 = 5+9*z at h3
  have hprefix : wordPrefix q 4 = [9,9,11,5+9*z] := by
    rw [prefix_four,h0,h1,h2,h3]
  have hK7 := nine_nine_eleven_width_seven q K z ha hK hz hprefix
  exact ⟨hr0,e,K,z,n,he,hKL,hK7,hz,hn,hw,hcols,ho,hprefix,htail,hlow,hterminal⟩

theorem actual_ten_nine_one_last_bit_zero
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,9,1,7+9*r]) : r = 0 :=
  (actual_ten_nine_one_growing_history t L r d hL hr hd hp).1

def OneZeroElevenEightRestrictedHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K r n, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 4 ≤ K ∧
    r < 2 ∧ n < 2 ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧
    wordPrefix (columnSum e K) 4 = [10,9,1,7+9*r] ∧
    OverflowTail [0,11,8] (segment (columnSum e K) 1 3) 10 1 1 ∧
    SevenColumn.carry (7+9*r) n = r ∧
    TenNineOneGrowingHistory (t-1) K r e

theorem one_zero_eleven_eight_restrict_history
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (history : OneZeroElevenEightGrowingHistory t L d) :
    OneZeroElevenEightRestrictedHistory t L d := by
  obtain ⟨e,K,r,n,he,hKL,hK,hr,hn,hw,hcols,ho,hp,htail,hterminal⟩ := history
  have hnew := actual_ten_nine_one_growing_history (t-1) K r e
    (by omega) hr he hp
  exact ⟨e,K,r,n,he,hKL,hK,hr,hn,hw,hcols,ho,hp,htail,hterminal,hnew⟩

theorem one_zero_eleven_eight_restrict_preserves_history
    (t L : Nat) (d : Nat → Nat)
    (history : OneZeroElevenEightRestrictedHistory t L d) :
    OneZeroElevenEightGrowingHistory t L d := by
  obtain ⟨e,K,r,n,he,hKL,hK,hr,hn,hw,hcols,ho,hp,htail,hterminal,_hnew⟩ := history
  exact ⟨e,K,r,n,he,hKL,hK,hr,hn,hw,hcols,ho,hp,htail,hterminal⟩

theorem ten_nine_one_earlier_actual_source
    (t L r : Nat) (d : Nat → Nat)
    (history : TenNineOneGrowingHistory t L r d) :
    r = 0 ∧ ∃ e K z n, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      7 ≤ K ∧ z < 2 ∧ n < 2 ∧
      wordPrefix (columnSum e K) 4 = [9,9,11,5+9*z] ∧
      SevenColumn.carry (5+9*z) 1 = z ∧ SevenColumn.carry (5+9*z) n = z := by
  obtain ⟨hr0,e,K,z,n,he,hKL,hK,hz,hn,_hw,_hcols,_ho,hp,_htail,hlow,hterminal⟩ := history
  exact ⟨hr0,e,K,z,n,he,hKL,hK,hz,hn,hp,hlow,hterminal⟩

#print axioms one_six_small_growing_impossible
#print axioms actual_one_six_two_impossible
#print axioms ten_nine_one_nongrowing_source
#print axioms five_four_ten_high_growing_impossible
#print axioms five_four_ten_nongrowing_source
#print axioms two_twelve_four_nongrowing_source
#print axioms actual_two_twelve_four_impossible
#print axioms actual_five_four_ten_impossible
#print axioms actual_ten_nine_one_growing_predecessor
#print axioms ten_nine_one_growing_source
#print axioms nine_nine_eleven_width_seven
#print axioms actual_ten_nine_one_growing_history
#print axioms actual_ten_nine_one_last_bit_zero
#print axioms one_zero_eleven_eight_restrict_history
#print axioms one_zero_eleven_eight_restrict_preserves_history
#print axioms ten_nine_one_earlier_actual_source

end Actual196TwoFourteenPZeroAOne
