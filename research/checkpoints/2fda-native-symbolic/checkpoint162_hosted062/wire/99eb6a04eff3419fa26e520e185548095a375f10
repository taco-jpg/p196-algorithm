import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode
import P196.Actual196FourteenSourceNineReturnSlice02
import P196.Actual196EightZeroObstruction

/-!
The actual SAME P=[7,8,6,9,4] growing source keeps its complete fourth/fifth
correlation. Existing three-large and sixteen-one obstructions are reused
with their exact time/width guards. The new b0 contradiction uses either the
fifth0 or the full fourth-column chain, never the bare first-three prefix.
Source-only candidate. All native stages remain Root-owned.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Exact attributed structural copy from 15e7c5b19feea8b528b00bf98f265d33aaa707f5; zero new credit. -/
private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- Exact attributed structural copy from 15e7c5b19feea8b528b00bf98f265d33aaa707f5; zero new credit. -/
private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

/-- Exact attributed structural copy from 15e7c5b19feea8b528b00bf98f265d33aaa707f5; zero new credit. -/
private theorem actual_nongrowing_five_relation
    (t L u v w x y : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [u,v,w,x,y])
    (hmode : ∀ q K, Admissible K q → 5 ≤ K →
      wordPrefix (nextColumns q K) 5 = [u,v,w,x,y] →
      DecimalDigits.carry q K = 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [u,v,w,x,y] (wordPrefix (columnSum e K) 5) 0 0 := by
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 5 [u,v,w,x,y] ha hK ho hip⟩

/-- Exact attributed structural copy from 15e7c5b19feea8b528b00bf98f265d33aaa707f5; zero new credit. -/
private theorem fixed_growing_five_frame
    (v a b c e : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,e]) :
    q 0 = overflowFirst v ∧
      OverflowTail [a,b,c,e] (segment q 1 4)
        (overflowFirst v) (SevenColumn.carry (overflowFirst v) 0) 1 := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : v = 1 + lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = overflowFirst v := heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [a,b,c,e] at hrest
  rw [hrest,hzero] at htail
  exact ⟨hzero,htail⟩

/-- Exact attributed structural copy from 15e7c5b19feea8b528b00bf98f265d33aaa707f5; zero new credit. -/
private theorem fixed_prefix_five_of_tail
    (q : Nat → Nat) (u v w x y : Nat)
    (hzero : q 0 = u) (hsegment : segment q 1 4 = [v,w,x,y]) :
    wordPrefix q 5 = [u,v,w,x,y] := by
  have h := congrArg (fun s : List Nat => u :: s) hsegment
  change [u,q 1,q 2,q 3,q 4] = [u,v,w,x,y] at h
  rw [prefix_five,hzero]
  exact h

/-- Exact attributed structural copy from 15e7c5b19feea8b528b00bf98f265d33aaa707f5; zero new credit. -/
private theorem fourteen_arm_prefix_three
    (q : Nat → Nat) (a b c d e : Nat)
    (hp : wordPrefix q 5 = [a,b,c,d,e]) :
    wordPrefix q 3 = [a,b,c] := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  rw [prefix_three,h0,h1,h2]

private theorem final_p_sixteen_ten_five_thirteen_nongrowing_source
    (src : List Nat) (h : NoOverflow [16,10,5,13] src 0 0) :
    src = [8,5,2,16] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAraw,hpraw,hAlow⟩ := nongrowing_inverse_unique 16 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hAeq : A = 8 := by simpa using hAraw
  have hpeq : p = 0 := by simpa using hpraw
  rw [hAlow,hpeq] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBraw,hqraw,hBlow⟩ := nongrowing_inverse_unique 10 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hBeq : B = 5 := by simpa using hBraw
  have hqeq : q = 0 := by simpa using hqraw
  rw [hBlow,hqeq] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCraw,hrraw,hClow⟩ := nongrowing_inverse_unique 5 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have hCeq : C = 2 := by simpa using hCraw
  have hreq : r = 1 := by simpa using hrraw
  rw [hClow,hreq] at tail2
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDraw,_hzraw,_hDlow⟩ := nongrowing_inverse_unique 13 D 0 1 z
    (by decide) (by decide) (by decide) hD (by decide) hz hy3 hv3
  have hDeq : D = 16 := by simpa using hDraw
  cases tail3
  rw [hs0,hAeq,hs1,hBeq,hs2,hCeq,hs3,hDeq]

private theorem final_p_eight_five_two_sixteen_nongrowing_source
    (src : List Nat) (h : NoOverflow [8,5,2,16] src 0 0) :
    src = [4,2,11,7] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAraw,hpraw,hAlow⟩ := nongrowing_inverse_unique 8 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hAeq : A = 4 := by simpa using hAraw
  have hpeq : p = 0 := by simpa using hpraw
  rw [hAlow,hpeq] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBraw,hqraw,hBlow⟩ := nongrowing_inverse_unique 5 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hBeq : B = 2 := by simpa using hBraw
  have hqeq : q = 1 := by simpa using hqraw
  rw [hBlow,hqeq] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCraw,hrraw,hClow⟩ := nongrowing_inverse_unique 2 C 0 1 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have hCeq : C = 11 := by simpa using hCraw
  have hreq : r = 0 := by simpa using hrraw
  rw [hClow,hreq] at tail2
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDraw,_hzraw,_hDlow⟩ := nongrowing_inverse_unique 16 D 1 0 z
    (by decide) (by decide) (by decide) hD (by decide) hz hy3 hv3
  have hDeq : D = 7 := by simpa using hDraw
  cases tail3
  rw [hs0,hAeq,hs1,hBeq,hs2,hCeq,hs3,hDeq]

private theorem final_p_four_two_eleven_seven_nongrowing_source
    (src : List Nat) (h : NoOverflow [4,2,11,7] src 0 0) :
    src = [2,1,5,13] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAraw,hpraw,hAlow⟩ := nongrowing_inverse_unique 4 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hAeq : A = 2 := by simpa using hAraw
  have hpeq : p = 0 := by simpa using hpraw
  rw [hAlow,hpeq] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBraw,hqraw,hBlow⟩ := nongrowing_inverse_unique 2 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hBeq : B = 1 := by simpa using hBraw
  have hqeq : q = 0 := by simpa using hqraw
  rw [hBlow,hqeq] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCraw,hrraw,hClow⟩ := nongrowing_inverse_unique 11 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have hCeq : C = 5 := by simpa using hCraw
  have hreq : r = 1 := by simpa using hrraw
  rw [hClow,hreq] at tail2
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDraw,_hzraw,_hDlow⟩ := nongrowing_inverse_unique 7 D 0 1 z
    (by decide) (by decide) (by decide) hD (by decide) hz hy3 hv3
  have hDeq : D = 13 := by simpa using hDraw
  cases tail3
  rw [hs0,hAeq,hs1,hBeq,hs2,hCeq,hs3,hDeq]

private theorem final_p_two_one_five_thirteen_nongrowing_source
    (src : List Nat) (h : NoOverflow [2,1,5,13] src 0 0) :
    src = [1,0,12,16] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAraw,hpraw,hAlow⟩ := nongrowing_inverse_unique 2 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hAeq : A = 1 := by simpa using hAraw
  have hpeq : p = 0 := by simpa using hpraw
  rw [hAlow,hpeq] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBraw,hqraw,hBlow⟩ := nongrowing_inverse_unique 1 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hBeq : B = 0 := by simpa using hBraw
  have hqeq : q = 1 := by simpa using hqraw
  rw [hBlow,hqeq] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCraw,hrraw,hClow⟩ := nongrowing_inverse_unique 5 C 0 1 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have hCeq : C = 12 := by simpa using hCraw
  have hreq : r = 1 := by simpa using hrraw
  rw [hClow,hreq] at tail2
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDraw,_hzraw,_hDlow⟩ := nongrowing_inverse_unique 13 D 1 1 z
    (by decide) (by decide) (by decide) hD (by decide) hz hy3 hv3
  have hDeq : D = 16 := by simpa using hDraw
  cases tail3
  rw [hs0,hAeq,hs1,hBeq,hs2,hCeq,hs3,hDeq]

private theorem final_p_seven_eight_six_nongrowing_source
    (src : List Nat) (h : NoOverflow [7,8,6] src 0 0) :
    src = [3,14,2] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAraw,hpraw,hAlow⟩ := nongrowing_inverse_unique 7 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hAeq : A = 3 := by simpa using hAraw
  have hpeq : p = 1 := by simpa using hpraw
  rw [hAlow,hpeq] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBraw,hqraw,hBlow⟩ := nongrowing_inverse_unique 8 B 0 1 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hBeq : B = 14 := by simpa using hBraw
  have hqeq : q = 0 := by simpa using hqraw
  rw [hBlow,hqeq] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCraw,_hrraw,_hClow⟩ := nongrowing_inverse_unique 6 C 1 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have hCeq : C = 2 := by simpa using hCraw
  cases tail2
  rw [hs0,hAeq,hs1,hBeq,hs2,hCeq]

private theorem final_p_one_zero_twelve_sixteen_growing_impossible
    (src : List Nat) (h : OverflowTail [0,12,16] src 10 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  have hp0 : p = 0 := by
    simp only [SevenColumn.lowDigit] at hv0
    omega
  have hA9 : A = 9 := by
    simp only [SevenColumn.lowDigit] at hv0
    omega
  rw [hA9,hp0] at tail0
  change OverflowTail [12,16] _ 9 1 0 at tail0
  obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r,hr,hreverse1⟩ := tail1.outer_carry
  have hq0 : q = 0 := by
    simp only [SevenColumn.carry] at hy1
    omega
  have hB2 : B = 2 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv1 hreverse1
    omega
  rw [hB2,hq0] at tail1
  change OverflowTail [16] _ 2 0 0 at tail1
  obtain ⟨C,z,_s3,_hs2,_hC,hz,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hbound := growing_output_bounds 2 0 16 C z
    (by decide) hz hy2 hv2
  omega

private theorem final_p_two_one_five_growing_impossible
    (src : List Nat) (h : OverflowTail [1,5,13] src 11 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  have hp0 : p = 0 := by
    simp only [SevenColumn.lowDigit] at hv0
    omega
  have hA9 : A = 9 := by
    simp only [SevenColumn.lowDigit] at hv0
    omega
  rw [hA9,hp0] at tail0
  change OverflowTail [5,13] _ 9 1 0 at tail0
  obtain ⟨B,q,_s2,_hs1,_hB,hq,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
  omega

private theorem final_p_seven_eight_six_nine_four_growing_source
    (src : List Nat) (h : OverflowTail [8,6,9,4] src 16 1 1) :
    ∃ a b c d n, a < 2 ∧ b < 2 ∧ c < 2 ∧ d < 2 ∧ n < 2 ∧ d ≤ c ∧
      src = [1+9*a,5+9*b,4+9*c,9*d] ∧
      SevenColumn.carry (9*d) c = d ∧ SevenColumn.carry (9*d) n = d := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨q0,hq0,hreverse0⟩ := tail0.outer_carry
  obtain ⟨hAval,hAlow⟩ := growing_source_balance 7 1 1 A p q0
    (by decide) (by decide) (by decide) hA hp hq0 hy0 hv0 hreverse0
  rw [hAlow,hAval] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r0,hr0,hreverse1⟩ := tail1.outer_carry
  obtain ⟨hBval,hBlow⟩ := growing_source_balance 1 5 p B q r0
    (by decide) (by decide) hp hB hq hr0 hy1 hv1 hreverse1
  rw [hBlow,hBval] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨z0,hz0,hreverse2⟩ := tail2.outer_carry
  obtain ⟨hCval,hClow⟩ := growing_source_balance 5 4 q C r z0
    (by decide) (by decide) hq hC hr hz0 hy2 hv2 hreverse2
  rw [hClow,hCval] at tail2
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨n,hn,hreverse3⟩ := tail3.outer_carry
  have hlast : D = 9*z ∧ z ≤ r ∧ SevenColumn.carry D r = z := by
    have hrcases : r = 0 ∨ r = 1 := by omega
    rcases hrcases with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 hreverse3 ⊢ <;>
      omega
  obtain ⟨hDval,hzr,hDlow⟩ := hlast
  have hterminal : SevenColumn.carry (9*z) n = z := by
    simpa only [hDval] using hreverse3
  have hlower : SevenColumn.carry (9*z) r = z := by
    simpa only [hDval] using hDlow
  cases tail3
  exact ⟨p,q,r,z,n,hp,hq,hr,hz,hn,hzr,
    by rw [hs0,hAval,hs1,hBval,hs2,hCval,hs3,hDval],
    hlower,hterminal⟩

private theorem final_p_sixteen_ten_five_four_zero_nongrowing_impossible
    (src : List Nat) (h : NoOverflow [16,10,5,4,0] src 0 0) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_hAraw,hpraw,hAlow⟩ := nongrowing_inverse_unique 16 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hp0 : p = 0 := by simpa using hpraw
  rw [hAlow,hp0] at tail0
  obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_hBraw,hqraw,hBlow⟩ := nongrowing_inverse_unique 10 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hq0 : q = 0 := by simpa using hqraw
  rw [hBlow,hq0] at tail1
  obtain ⟨C,r,_s3,_hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨_hCraw,hrraw,hClow⟩ := nongrowing_inverse_unique 5 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have hr1 : r = 1 := by simpa using hrraw
  rw [hClow,hr1] at tail2
  obtain ⟨D,z,_s4,_hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨_hDraw,hzraw,hDlow⟩ := nongrowing_inverse_unique 4 D 0 1 z
    (by decide) (by decide) (by decide) hD (by decide) hz hy3 hv3
  have hz0 : z = 0 := by simpa using hzraw
  rw [hDlow,hz0] at tail3
  obtain ⟨E,n,_s5,_hs4,_hE,_hn,hy4,hv4,_tail4⟩ := nongrowing_uncons tail3
  have hsmall : E+n < 10 := by
    simp only [SevenColumn.carry] at hy4
    omega
  change 0 = (E+1)%10+(E+n)%10 at hv4
  rw [Nat.mod_eq_of_lt hsmall] at hv4
  have hE0 : E = 0 := by omega
  subst E
  omega

private theorem final_p_prefix_four_of_five
    (q : Nat → Nat) (A B C D E : Nat)
    (hp : wordPrefix q 5 = [A,B,C,D,E]) :
    wordPrefix q 4 = [A,B,C,D] := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  change q 0 = A at h0
  change q 1 = B at h1
  change q 2 = C at h2
  change q 3 = D at h3
  rw [prefix_four,h0,h1,h2,h3]

private theorem final_p_actual_width_five_age_two
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L) : 2 ≤ t := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,_hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have htprev := actual_width_four_positive (t-1) K e (by omega) he
  omega

theorem actual_five_family_one_zero_twelve_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,0,12,16]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hw,hmap,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  have hadm : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have hip := (image_four (columnSum e K) K L d (by omega) hmap).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 0 12 16
    (by decide) (by decide) (columnSum e K) K hadm (by omega) ho hip
  exact final_p_one_zero_twelve_sixteen_growing_impossible _ htail

private theorem final_p_actual_two_one_five_thirteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,1,5,13]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 1 5 13 d hL hd hp (by
      intro q K ha hK hip
      exact short_forward_nongrowing 2 [1,5,13] (by decide) (by decide)
        final_p_two_one_five_growing_impossible q K ha
        (by change 4 ≤ K; exact hK) hip)
  have hs := final_p_two_one_five_thirteen_nongrowing_source _ hno
  exact actual_five_family_one_zero_twelve_sixteen_impossible
    (t-1) K e (by omega) he hs

private theorem final_p_actual_four_two_eleven_seven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,2,11,7]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 2 11 7 d hL hd hp (by
      intro q K ha hK hip
      apply short_forward_nongrowing 4 [2,11,7] (by decide) (by decide)
        (q := q) (K := K) (ha := ha)
        (hK := by change 4 ≤ K; exact hK) (hp := hip)
      intro src hsrc
      obtain ⟨A,p,_tail,_hs,_hA,hpBit,_hy,hv,_hrest⟩ := overflow_uncons hsrc
      change 2 = (A+1)%10+(13+p)%10 at hv
      omega)
  have hs := final_p_four_two_eleven_seven_nongrowing_source _ hno
  exact final_p_actual_two_one_five_thirteen_impossible
    (t-1) K e (by omega) he hs

private theorem final_p_actual_eight_five_two_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,5,2,16]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 8 5 2 16 d hL hd hp (by
      intro q K ha hK hip
      apply short_forward_nongrowing 8 [5,2,16] (by decide) (by decide)
        (q := q) (K := K) (ha := ha)
        (hK := by change 4 ≤ K; exact hK) (hp := hip)
      intro src hsrc
      obtain ⟨A,p,_tail,_hs,_hA,hpBit,_hy,hv,_hrest⟩ := overflow_uncons hsrc
      change 5 = (A+1)%10+(17+p)%10 at hv
      omega)
  have hs := final_p_eight_five_two_sixteen_nongrowing_source _ hno
  exact final_p_actual_four_two_eleven_seven_impossible
    (t-1) K e (by omega) he hs

theorem actual_five_family_sixteen_ten_five_thirteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,10,5,13]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 16 10 5 13 d hL hd hp (by
      intro q K ha _hK hip
      have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
      change nextColumns q K 0 = 16 at hhead
      exact forward_head_gt_ten_nongrowing q K ha (by omega))
  have hs := final_p_sixteen_ten_five_thirteen_nongrowing_source _ hno
  exact final_p_actual_eight_five_two_sixteen_impossible
    (t-1) K e (by omega) he hs

theorem actual_five_family_sixteen_ten_five_four_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [16,10,5,4,0]) : False := by
  obtain ⟨_e,_K,_he,_hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 16 10 5 4 0 d hL hd hp (by
      intro q K ha _hK hip
      have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
      change nextColumns q K 0 = 16 at hhead
      exact forward_head_gt_ten_nongrowing q K ha (by omega))
  exact final_p_sixteen_ten_five_four_zero_nongrowing_impossible _ hno

private theorem final_p_fixed_growing_ports
    (q : Nat → Nat) (K c d : Nat) (ha : Admissible K q)
    (hK : 6 ≤ K) (hc : c < 2) (_hd : d < 2) (hdc : d ≤ c)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix q 5 = [16,10,14,4+9*c,9*d])
    (himage : wordPrefix (nextColumns q K) 5 = [7,8,6,9,4]) :
    ∃ n, n < 2 ∧ DecimalDigits.carry q (K-5) = n ∧
      SevenColumn.carry (9*d) n = d ∧
      DecimalDigits.carry q 4 = c ∧ DecimalDigits.carry q 5 = d ∧
      DecimalDigits.carry q (K-1) = 1 ∧
      DecimalDigits.carry q (K-2) = 1 ∧
      DecimalDigits.carry q (K-3) = c ∧
      DecimalDigits.carry q (K-4) = d := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  change q 0 = 16 at h0
  change q 1 = 10 at h1
  change q 2 = 14 at h2
  change q 3 = 4+9*c at h3
  change q 4 = 9*d at h4
  have hlow3 : DecimalDigits.carry q 3 = 1 := by
    simp [DecimalDigits.carry,h0,h1,h2]
  have hl4 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).1
  change DecimalDigits.carry q 4 = (q 3+DecimalDigits.carry q 3)/10 at hl4
  rw [h3,hlow3] at hl4
  have hlow4 : DecimalDigits.carry q 4 = c := by omega
  have hl5 := (folded_carry_transition q K 4 (by omega) ha.2.2.2.1).1
  change DecimalDigits.carry q 5 = (q 4+DecimalDigits.carry q 4)/10 at hl5
  rw [h4,hlow4] at hl5
  have hlow5 : DecimalDigits.carry q 5 = d := by omega
  have hb4 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hb5 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (by omega)
  have hs3 := ha.2.2.2.1 3 (by omega)
  have hi3 : K-1-3 = K-4 := by omega
  have hsym3 : q (K-4) = q 3 := by simpa only [hi3] using hs3.symm
  have hindex : K-4 < K := by omega
  have hemit := folded_emission_overflow q K 4 (by omega) ho
  have hout4 := congrArg (fun xs : List Nat => xs.getD 4 0) himage
  change nextColumns q K 4 = 4 at hout4
  rw [hout4] at hemit
  have hframe4 : 4 = lowDigit (9*d) c +
      lowDigit (4+9*c) (DecimalDigits.carry q (K-4)) := by
    simpa only [extended,if_pos hindex,DecimalDigits.output,hsym3,h3,h4,hlow4,
      SevenColumn.lowDigit] using hemit
  have hupper4 : DecimalDigits.carry q (K-4) = d := by
    simp only [SevenColumn.lowDigit] at hframe4
    omega
  have hr3 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi3,h3,hupper4] at hr3
  have hupper3 : DecimalDigits.carry q (K-3) = c := by omega
  have hr2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  have hi2 : K-1-2 = K-3 := by omega
  rw [hi2,h2,hupper3] at hr2
  have hupper2 : DecimalDigits.carry q (K-2) = 1 := by omega
  have hr1 := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
  have hi1 : K-1-1 = K-2 := by omega
  rw [hi1,h1,hupper2] at hr1
  have hupper1 : DecimalDigits.carry q (K-1) = 1 := by omega
  have hr4 := (folded_carry_transition q K 4 (by omega) ha.2.2.2.1).2
  have hi4 : K-1-4 = K-5 := by omega
  rw [hi4,h4,hupper4] at hr4
  have hterminal : SevenColumn.carry (9*d) (DecimalDigits.carry q (K-5)) = d := by
    simpa only [SevenColumn.carry] using hr4.symm
  exact ⟨DecimalDigits.carry q (K-5),by omega,rfl,hterminal,
    hlow4,hlow5,hupper1,hupper2,hupper3,hupper4⟩

theorem actual_five_family_final_p_fixed_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [7,8,6,9,4]) :
    ∃ e K c dBit n, Canonical (orbit 196 (t-1)) e K ∧ 6 ≤ K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      c < 2 ∧ dBit < 2 ∧ n < 2 ∧ dBit ≤ c ∧
      wordPrefix (columnSum e K) 5 = [16,10,14,4+9*c,9*dBit] ∧
      OverflowTail [8,6,9,4] (segment (columnSum e K) 1 4) 16 1 1 ∧
      DecimalDigits.carry (columnSum e K) 4 = c ∧
      DecimalDigits.carry (columnSum e K) 5 = dBit ∧
      DecimalDigits.carry (columnSum e K) (K-1) = 1 ∧
      DecimalDigits.carry (columnSum e K) (K-2) = 1 ∧
      DecimalDigits.carry (columnSum e K) (K-3) = c ∧
      DecimalDigits.carry (columnSum e K) (K-4) = dBit ∧
      DecimalDigits.carry (columnSum e K) (K-5) = n ∧
      SevenColumn.carry (9*dBit) n = dBit := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 6 ≤ K := by omega
  have hip := (image_five q K L d (by omega) hmap).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · have hip3 := fourteen_arm_prefix_three (nextColumns q K) 7 8 6 9 4 hip
      have hno := nongrowing_prefix q K 3 [7,8,6] hadm (by omega) hzero hip3
      have hsource := final_p_seven_eight_six_nongrowing_source _ hno
      have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
      change q 0 = 3 at h0
      change q 1 = 14 at h1
      have ht2 := final_p_actual_width_five_age_two (t-1) K e (by omega) he
      exact False.elim
        (Actual196FourteenSourceNineReturnSlice.actual_three_large_impossible
          (t-1) K e ht2 (by omega) he h0 (by change 13 ≤ q 1; omega))
    · have hbound := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  obtain ⟨hzeroRaw,htail⟩ := fixed_growing_five_frame 7 8 6 9 4 q K hadm (by omega) ho hip
  have hzero : q 0 = 16 := by simpa [overflowFirst] using hzeroRaw
  change OverflowTail [8,6,9,4] (segment q 1 4) 16 1 1 at htail
  obtain ⟨a,b,c,dBit,_n0,ha,hb,hc,hdBit,_hn0,hdc,hsegment,_hlower0,_hterminal0⟩ :=
    final_p_seven_eight_six_nine_four_growing_source _ htail
  have hsource := fixed_prefix_five_of_tail q 16
    (1+9*a) (5+9*b) (4+9*c) (9*dBit) hzero hsegment
  have ha1 : a = 1 := by
    by_cases ha0 : a = 0
    · have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
      change q 1 = 1+9*a at h1
      have h1fixed : columnSum e K 1 = 1 := by
        simpa only [ha0,Nat.mul_zero,Nat.add_zero] using h1
      exact False.elim
        (Actual196EightZeroObstruction.actual_sixteen_one_impossible
          (t-1) K e (by omega) he hzero h1fixed)
    · omega
  have hb1 : b = 1 := by
    by_cases hb0 : b = 0
    · by_cases hc0 : c = 0
      · have hd0 : dBit = 0 := by omega
        have hp0 : wordPrefix (columnSum e K) 5 = [16,10,5,4,0] := by
          simpa only [ha1,hb0,hc0,hd0] using hsource
        exact False.elim
          (actual_five_family_sixteen_ten_five_four_zero_impossible
            (t-1) K e hK he hp0)
      · have hc1 : c = 1 := by omega
        have hp4raw := final_p_prefix_four_of_five q 16
          (1+9*a) (5+9*b) (4+9*c) (9*dBit) hsource
        have hp4 : wordPrefix (columnSum e K) 4 = [16,10,5,13] := by
          simpa only [ha1,hb0,hc1] using hp4raw
        exact False.elim
          (actual_five_family_sixteen_ten_five_thirteen_impossible
            (t-1) K e (by omega) he hp4)
    · omega
  have hpFixed : wordPrefix q 5 = [16,10,14,4+9*c,9*dBit] := by
    simpa only [ha1,hb1] using hsource
  obtain ⟨n,hn,hupper5,hterminal,hlow4,hlow5,hupper1,hupper2,hupper3,hupper4⟩ :=
    final_p_fixed_growing_ports q K c dBit hadm hK hc hdBit hdc ho hpFixed hip
  exact ⟨e,K,c,dBit,n,he,hK,hKL,hw,hmap,ho,hc,hdBit,hn,hdc,
    hpFixed,htail,hlow4,hlow5,hupper1,hupper2,hupper3,hupper4,hupper5,hterminal⟩

#print axioms actual_five_family_one_zero_twelve_sixteen_impossible
#print axioms actual_five_family_sixteen_ten_five_thirteen_impossible
#print axioms actual_five_family_sixteen_ten_five_four_zero_impossible
#print axioms actual_five_family_final_p_fixed_growing_history

end Actual196TwoFourteenOuterOneZero
