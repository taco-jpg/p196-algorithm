import P196.Actual196FourteenSourceEighteenZeroReturnSourceForms

/-!
Bounded native preparation of the unchanged actual width-minus-two Return.
All declarations are exact original925ea source slices except recorded scalar proof refinements.
Original private utilities have visibility-only changes for cross-file reuse.
All original public statements and SAME actual witnesses are retained.
Native official replay and endpoint audit remain separate.
-/
namespace Actual196FourteenSourceEighteenZeroReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem mode_ten_eighteen_four
    (u v : Nat) (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 4 ≤ K) (hp : wordPrefix (nextColumns q K) 4 = [10,18,u,v]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
    change nextColumns q K 0 = 10 at h0
    change nextColumns q K 1 = 18 at h1
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 := ha.2.2.1 0 ha.1
    have hzero : q 0 = 9 := by
      simp only [SevenColumn.lowDigit] at hout
      omega
    have htail := actual_overflowTail q K 1 1 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail [nextColumns q K 1] [q 1] (q 0)
      (SevenColumn.carry (q 0) 0) 1 at htail
    rw [h1,hzero] at htail
    change OverflowTail [18] [q 1] 9 0 1 at htail
    obtain ⟨A,z,_tail,_hs,_hA,hz,hy,heq,_rest⟩ := overflow_uncons htail
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy heq
    omega

theorem five_nine_family_growing_impossible
    (z u v : Nat) (hz : z < 2) (hu : u < 2) (hv : v < 2) (huv : u ≤ v)
    (s : List Nat) (h : OverflowTail [9,4*u,10*u+(2+z+9*v)/2] s 14 1 1) : False := by
  obtain ⟨A,B,C,p,q,j,n,_hs,hA,hB,_hC,hp,hq,hj,_hn,hy0,hv0,hy1,hv1,hy2,hv2,_hy3⟩ :=
    overflow_three_view 9 (4*u) (10*u+(2+z+9*v)/2) 14 s h
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 5 4 1 A p q
    (by decide) (by decide) (by decide) hA hp hq hy0 hv0 hy1
  rw [hAlow,hAeq] at hv1
  rw [hAeq] at hy1
  have hbound := growing_output_bounds 4 p (4*u) B q hp hq hy1 hv1
  have hu1 : u = 1 := by omega
  have hvone : v = 1 := by omega
  have hmiddle : 4 = lowDigit B p + lowDigit (4+9*p) q := by
    simpa only [hu1,Nat.mul_one] using hv1
  obtain ⟨hBeq,hBlow,_hqp⟩ :=
    growing_equal_balance 4 p B q j hp hB hq hj hy1 hmiddle hy2
  rw [hAlow,hBlow,hBeq] at hv2
  rw [hBeq] at hy2
  have hlast := growing_output_bounds 0 q (10*u+(2+z+9*v)/2) C j hq hj
    (by simpa only [Nat.zero_add] using hy2)
    (by simpa only [Nat.zero_add] using hv2)
  omega

theorem mode_five_nine_family
    (z u v : Nat) (hz : z < 2) (hu : u < 2) (hv : v < 2) (huv : u ≤ v)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [5,9,4*u,10*u+(2+z+9*v)/2]) :
    DecimalDigits.carry q K = 0 := by
  exact short_forward_nongrowing 5 [9,4*u,10*u+(2+z+9*v)/2] (by decide) (by decide)
    (five_nine_family_growing_impossible z u v hz hu hv huv)
    q K ha (by change 4 ≤ K; exact hK) hp

theorem two_nine_ten_zero_growing_impossible
    (s : List Nat) (h : OverflowTail [9,10,0] s 11 1 1) : False := by
  obtain ⟨A,B,C,p,q,j,n,_hs,hA,hB,_hC,hp,hq,hj,_hn,hy0,hv0,hy1,hv1,hy2,hv2,_hy3⟩ :=
    overflow_three_view 9 10 0 11 s h
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 2 7 1 A p q
    (by decide) (by decide) (by decide) hA hp hq hy0 hv0 hy1
  rw [hAlow,hAeq] at hv1
  rw [hAeq] at hy1
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 7 3 p B q j
    (by decide) (by decide) hp hB hq hj hy1 hv1 hy2
  rw [hAlow,hBlow,hBeq] at hv2
  rw [hBeq] at hy2
  have hlast := growing_output_bounds 3 q 0 C j hq hj hy2 hv2
  omega

theorem two_nine_ten_zero_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [2,9,10,0] s 0 0) : False := by
  obtain ⟨A,B,C,D,p,q,j,n,_hs,hA,hB,hC,hD,hp,hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 9 10 0 s h
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2 hv2 hy3 hv3
  omega

theorem actual_two_nine_ten_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,10,0]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 2 [9,10,0] (by decide) (by decide)
      two_nine_ten_zero_growing_impossible q K ha (by change 4 ≤ K; exact hK) hip
  obtain ⟨e,K,_he,_hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 9 10 0 d hL hd hp hmode
  exact two_nine_ten_zero_nongrowing_impossible _ hno

theorem one_seven_four_growing_impossible
    (s : List Nat) (h : OverflowTail [7,4] s 10 1 1) : False := by
  obtain ⟨A,B,z,u,n,_hs,hA,_hB,hz,hu,_hn,hy0,hv0,hy1,hv1,_hy2⟩ :=
    overflow_two_view 7 4 10 s h
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 6 1 A z u
    (by decide) (by decide) (by decide) hA hz hu hy0 hv0 hy1
  rw [hAlow,hAeq] at hv1
  rw [hAeq] at hy1
  have hlast := growing_output_bounds 6 z 4 B u hz hu hy1 hv1
  omega

theorem actual_one_seven_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,7,4]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [7,4] (by decide) (by decide)
    one_seven_four_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  omega

theorem mode_two_fourteen_nine
    (v : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [2,14,9,v]) :
    DecimalDigits.carry q K = 0 := by
  have hdead : ∀ s, OverflowTail [14,9,v] s 11 1 1 → False := by
    intro s h
    obtain ⟨A,z,_tail,_hs,_hA,hz,_hy,heq,_rest⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at heq
    omega
  exact short_forward_nongrowing 2 [14,9,v] (by decide) (by decide)
    hdead q K ha (by change 4 ≤ K; exact hK) hp

theorem actual_two_fourteen_nine_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,9,v]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 14 9 v d hL hd hp (mode_two_fourteen_nine v)
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp',hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 14 9 v _ hno
  have heq : A = 1 ∧ B = 7 ∧ C = 4 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2 hv2
    omega
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  change columnSum e K 0 = A at h0
  change columnSum e K 1 = B at h1
  change columnSum e K 2 = C at h2
  have hsource : wordPrefix (columnSum e K) 3 = [1,7,4] := by
    rw [prefix_three,h0,h1,h2,heq.1,heq.2.1,heq.2.2]
  exact actual_one_seven_four_impossible (t-1) K e (by omega) he hsource

theorem ten_eighteen_family_width
    (L z u v : Nat) (q : Nat → Nat) (hL : 6 ≤ L)
    (hz : z < 2) (hu : u < 2) (hv : v < 2) (ha : Admissible L q)
    (hp : wordPrefix q 4 = [10,18,9*u,2+z+9*v]) : 7 ≤ L := by
  have _hu_preserved := hu
  have _hv_preserved := hv
  by_cases hn : 7 ≤ L
  · exact hn
  · exfalso
    have hi : L-1-2 = 3 := by omega
    have hs := ha.2.2.2.1 2 (by omega)
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    change q 2 = 9*u at h2
    change q 3 = 2+z+9*v at h3
    rw [hi,h2,h3] at hs
    omega

theorem two_fourteen_width_eight
    (L : Nat) (q : Nat → Nat) (hL : 7 ≤ L) (ha : Admissible L q)
    (hp : wordPrefix q 4 = [2,14,11,17]) : 8 ≤ L := by
  by_cases hn : 8 ≤ L
  · exact hn
  · exfalso
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    change q 3 = 17 at h3
    have heven := ha.2.2.2.2 3 (by omega) (by omega)
    rw [h3] at heven
    omega

end Actual196FourteenSourceEighteenZeroReturn
