import P196.Actual196FiveFamilyFinalFReuse

/-!
F fifth-column arithmetic. Existing generic frame helpers are attributed to
ec22d67233a3ea82033ae4e4b69086485d1053ec with zero structural novelty.
No orbit enumeration or inverse certificate is used.
-/
namespace Actual196FiveFamilyFinalF

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FiveFamilyFinalFReuse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

theorem actual_nongrowing_five_relation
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

theorem growing_five_frame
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

theorem prefix_five_of_tail
    (q : Nat → Nat) (u v w x y : Nat)
    (hzero : q 0 = u) (hsegment : segment q 1 4 = [v,w,x,y]) :
    wordPrefix q 5 = [u,v,w,x,y] := by
  have h := congrArg (fun s : List Nat => u :: s) hsegment
  change [u,q 1,q 2,q 3,q 4] = [u,v,w,x,y] at h
  rw [prefix_five,hzero]
  exact h

theorem first_three_of_five
    (q : Nat → Nat) (a b c d e : Nat)
    (hp : wordPrefix q 5 = [a,b,c,d,e]) :
    wordPrefix q 3 = [a,b,c] := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  rw [Actual196FourteenSourceEighteenZeroReturn.prefix_three,h0,h1,h2]

theorem first_four_of_five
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
  rw [Actual196FourteenSourceEighteenZeroReturn.prefix_four,h0,h1,h2,h3]

theorem ng_sixteen_ten_fourteen_thirteen
    (d : Nat) (hd : d < 2)
    (src : List Nat) (h : NoOverflow [16,10,14,13,9*d] src 0 0) :
    src = [8,5,7,6,10] ∨ src = [8,5,7,6,9] ∨ src = [8,5,7,6,14] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 8 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 8 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 5 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 5 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 7 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 7 0 = 0 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 6 ∧ z3 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 6 0 = 0 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 10 ∨ a4 = 9 ∨ a4 = 14 := by
    have hreverse : (a4+z4)/10 = 1 := hy4
    have hsum : 10 ≤ a4+z4 ∧ a4+z4 < 20 := by omega
    have hlo : 9 ≤ a4 := by omega
    by_cases ha9 : a4 = 9
    · exact Or.inr (Or.inl ha9)
    · have ha10 : 10 ≤ a4 := by omega
      have hmoda : (a4+0)%10 = a4-10 := by omega
      have hmods : (a4+z4)%10 = a4+z4-10 := by omega
      have hvalue : 9*d = (a4+0)%10 + (a4+z4)%10 := hv4
      rw [hmoda,hmods] at hvalue
      have hdcases : d = 0 ∨ d = 1 := by omega
      rcases hdcases with hd0 | hd1
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (by omega))
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rcases hlast with rfl | rfl | rfl <;> simp

theorem ng_eight_five_seven_six
    (E : Nat) (hE : E = 10 ∨ E = 9 ∨ E = 14)
    (src : List Nat) (h : NoOverflow [8,5,7,6,E] src 0 0) :
    src = [4,2,13,12,14] ∨ src = [4,2,13,12,16] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 4 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 4 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 2 ∧ z1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 13 ∧ z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 13 0 = 1 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 12 ∧ z3 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 12 1 = 1 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 14 ∨ a4 = 16 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rcases hlast with rfl | rfl <;> simp

theorem ng_four_two_thirteen_twelve
    (E : Nat) (hE : E = 14 ∨ E = 16)
    (src : List Nat) (h : NoOverflow [4,2,13,12,E] src 0 0) :
    src = [2,1,6,16,6] ∨ src = [2,1,6,16,7] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 2 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 1 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 1 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 6 ∧ z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 6 0 = 0 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 16 ∧ z3 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 16 0 = 1 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 6 ∨ a4 = 7 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rcases hlast with rfl | rfl <;> simp

theorem ng_two_one_six_sixteen
    (E : Nat) (hE : E = 6 ∨ E = 7)
    (src : List Nat) (h : NoOverflow [2,1,6,16,E] src 0 0) :
    src = [1,0,13,7,13] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 1 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 1 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 0 ∧ z1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 0 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 13 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 13 0 = 1 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 7 ∧ z3 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 7 1 = 0 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 13 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rw [hlast]

theorem ng_ten_nine_three_four
    (E : Nat) (hE : E = 9 ∨ E = 18)
    (src : List Nat) (h : NoOverflow [10,9,3,4,E] src 0 0) :
    src = [5,4,11,11,14] ∨ src = [5,4,11,11,18] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 5 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 5 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 4 ∧ z1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 4 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 11 ∧ z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 11 0 = 1 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 11 ∧ z3 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 11 1 = 1 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 14 ∨ a4 = 18 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rcases hlast with rfl | rfl <;> simp

theorem ng_ten_nine_three_thirteen

    (src : List Nat) (h : NoOverflow [10,9,3,13,18] src 0 0) :
    src = [5,4,11,16,8] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 5 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 5 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 4 ∧ z1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 4 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 11 ∧ z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 11 0 = 1 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 16 ∧ z3 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 16 1 = 1 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 8 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rw [hlast]

theorem ng_four_fourteen_sixteen_four

    (src : List Nat) (h : NoOverflow [4,14,16,4,9] src 0 0) :
    src = [2,7,8,2,4] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 2 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 7 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 7 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 8 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 8 0 = 0 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 2 ∧ z3 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 4 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rw [hlast]

theorem ng_four_fourteen_sixteen_nine

    (src : List Nat) (h : NoOverflow [4,14,16,9,8] src 0 0) :
    src = [2,7,8,4,14] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 2 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 7 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 7 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 8 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 8 0 = 0 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 4 ∧ z3 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 4 0 = 0 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rw [hlast]

theorem two_one_six_growing_impossible
    (E : Nat) (src : List Nat)
    (h : OverflowTail [1,6,E] src 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨_hp,hz0,ha9,hlow⟩ := growing_minus_one_balance
    2 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hz0] at tail1
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hm := Nat.mod_lt (b+1) (by decide : 0 < 10)
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
  omega

theorem five_four_eleven_eleven_fifth_growing_impossible
    (E : Nat) (hE : 10 ≤ E) (src : List Nat)
    (h : OverflowTail [4,11,11,E] src 14 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨_hp,hz0,ha9,hlow⟩ := growing_minus_one_balance
    5 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hz0] at tail1
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r,hr,hrev⟩ := tail2.outer_carry
  have hbw : b = 1 ∧ w = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 hrev
    omega
  rcases hbw with ⟨rfl,rfl⟩
  have hbl : SevenColumn.carry 1 1 = 0 := by decide
  rw [hbl] at tail2
  obtain ⟨c,x,_s3,_hs3,hc,hx,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hcx : c = 9 ∧ x = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases hcx with ⟨rfl,rfl⟩
  have hcl : SevenColumn.carry 9 0 = 0 := by decide
  rw [hcl] at tail3
  obtain ⟨e,y,_s4,_hs4,_he,hybit,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  have hm := Nat.mod_lt e (by decide : 0 < 10)
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
  omega

theorem two_seven_eight_two_fifth_growing_impossible
    (src : List Nat) (h : OverflowTail [7,8,2,4] src 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨r,hr,hrev⟩ := tail1.outer_carry
  obtain ⟨heq,hlow⟩ := growing_source_balance 2 5 1 a z r
    (by decide) (by decide) (by decide) ha hz hr hy hv hrev
  rw [hlow,heq] at tail1
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 3 z b w r2
    (by decide) (by decide) hz hb hw hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨c,x,_s3,_hs3,hc,hx,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨hw1,hx0,hc9,hlow3⟩ := growing_minus_one_balance
    3 w c x (by decide) hw hc hx hy3 hv3
  rw [hlow3,hc9,hx0] at tail3
  obtain ⟨e,y,_s4,_hs4,_he,hybit,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  have hm := Nat.mod_lt (e+1) (by decide : 0 < 10)
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
  omega

theorem two_seven_eight_four_fifth_growing_impossible
    (src : List Nat) (h : OverflowTail [7,8,4,14] src 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨r,hr,hrev⟩ := tail1.outer_carry
  obtain ⟨heq,hlow⟩ := growing_source_balance 2 5 1 a z r
    (by decide) (by decide) (by decide) ha hz hr hy hv hrev
  rw [hlow,heq] at tail1
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 3 z b w r2
    (by decide) (by decide) hz hb hw hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨c,x,_s3,_hs3,hc,hx,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 3 1 w c x r3
    (by decide) (by decide) hw hc hx hr3 hy3 hv3 hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨e,y,_s4,_hs4,_he,hybit,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  have hb4 := (growing_output_bounds 1 x 14 e y hx hybit hy4 hv4).2
  omega

theorem growing_one_zero_thirteen_seven_thirteen
    (src : List Nat) (h : OverflowTail [0,13,7,13] src 10 1 1) :
    src = [9,3,4,9] ∨ src = [9,3,4,18] ∨ src = [9,3,13,18] := by
  obtain ⟨a,z,_s1,hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨_hp,hz0,ha9,hlow⟩ := growing_minus_one_balance
    1 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hz0] at tail1
  obtain ⟨b,w,_s2,hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r,hr,hrev⟩ := tail2.outer_carry
  have hbw : b = 3 ∧ w = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 hrev
    omega
  rcases hbw with ⟨rfl,rfl⟩
  have hbl : SevenColumn.carry 3 1 = 0 := by decide
  rw [hbl] at tail2
  obtain ⟨c,x,_s3,hs3,hc,hx,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  have hcx : (c = 4 ∧ x = 0) ∨ (c = 13 ∧ x = 1) := by
    have hxcases : x = 0 ∨ x = 1 := by omega
    rcases hxcases with hx0 | hx1
    · have hreverse : (c+r3)/10 = 0 := by
        simpa only [hx0,SevenColumn.carry] using hrev3
      have hcsmall : c < 10 := by omega
      have hmod : c%10 = c := Nat.mod_eq_of_lt hcsmall
      have hvalue := hv3
      rw [hx0] at hvalue
      change 7 = c%10+3 at hvalue
      rw [hmod] at hvalue
      exact Or.inl ⟨by omega,hx0⟩
    · have hreverse : (c+r3)/10 = 1 := by
        simpa only [hx1,SevenColumn.carry] using hrev3
      have hvalue := hv3
      rw [hx1] at hvalue
      change 7 = c%10+4 at hvalue
      have hc9 : 9 ≤ c := by omega
      have hcne : c ≠ 9 := by
        intro heq
        rw [heq] at hvalue
        omega
      have hc10 : 10 ≤ c := by omega
      have hmod : c%10 = c-10 := by omega
      rw [hmod] at hvalue
      exact Or.inr ⟨by omega,hx1⟩
  obtain ⟨e,y,_s4,hs4,he,hybit,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨n,hn,hterminal⟩ := tail4.outer_carry
  have helast : (c = 4 ∧ (e = 9 ∨ e = 18)) ∨ (c = 13 ∧ e = 18) := by
    rcases hcx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hycases : y = 0 ∨ y = 1 := by omega
      rcases hycases with hy0 | hy1
      · have hterminal' : (e+n)/10 = 0 := by
          simpa only [hy0,SevenColumn.carry] using hterminal
        have hesmall : e < 10 := by omega
        have hmod : e%10 = e := Nat.mod_eq_of_lt hesmall
        have hvalue := hv4
        rw [hy0] at hvalue
        change 13 = e%10+4 at hvalue
        rw [hmod] at hvalue
        exact Or.inl ⟨rfl,Or.inl (by omega)⟩
      · have hterminal' : (e+n)/10 = 1 := by
          simpa only [hy1,SevenColumn.carry] using hterminal
        have he9 : 9 ≤ e := by omega
        have hvalue := hv4
        rw [hy1] at hvalue
        change 13 = e%10+5 at hvalue
        have hene : e ≠ 9 := by
          intro heq
          rw [heq] at hvalue
          omega
        have he10 : 10 ≤ e := by omega
        have hmod : e%10 = e-10 := by omega
        rw [hmod] at hvalue
        exact Or.inl ⟨rfl,Or.inr (by omega)⟩
    · have hycases : y = 0 ∨ y = 1 := by omega
      rcases hycases with hy0 | hy1
      · have hvalue := hv4
        rw [hy0] at hvalue
        change 13 = (e+1)%10+3 at hvalue
        have hbound := Nat.mod_lt (e+1) (by decide : 0 < 10)
        omega
      · have hterminal' : (e+n)/10 = 1 := by
          simpa only [hy1,SevenColumn.carry] using hterminal
        have he9 : 9 ≤ e := by omega
        have hmod : (e+1)%10 = e-9 := by omega
        have hvalue := hv4
        rw [hy1] at hvalue
        change 13 = (e+1)%10+4 at hvalue
        rw [hmod] at hvalue
        exact Or.inr ⟨rfl,by omega⟩
  cases tail4
  rw [hs1,hs2,hs3,hs4,ha9]
  rcases helast with ⟨rfl,he⟩ | ⟨rfl,rfl⟩
  · rcases he with rfl | rfl <;> simp
  · simp

theorem growing_ten_nine_three_cases
    (C E : Nat)
    (hcase : (C = 4 ∧ E = 9) ∨ (C = 4 ∧ E = 18) ∨ (C = 13 ∧ E = 18))
    (src : List Nat) (h : OverflowTail [9,3,C,E] src 9 0 1) :
    src = [9,13,0,9] ∨ src = [9,13,0,18] ∨
      src = [9,13,9,18] ∨ src = [9,13,18,18] := by
  obtain ⟨a,z,_s1,hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  have haz : a = 9 ∧ z = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
    omega
  rcases haz with ⟨rfl,rfl⟩
  have hal : SevenColumn.carry 9 0 = 0 := by decide
  rw [hal] at tail1
  obtain ⟨b,w,_s2,hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r,hr,hrev⟩ := tail2.outer_carry
  have hbw : b = 13 ∧ w = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 hrev
    omega
  rcases hbw with ⟨rfl,rfl⟩
  have hbl : SevenColumn.carry 13 0 = 1 := by decide
  rw [hbl] at tail2
  obtain ⟨c,x,_s3,hs3,hc,hx,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  have hcx : (C = 4 ∧ c = 0 ∧ x = 0) ∨
      (C = 4 ∧ c = 9 ∧ x = 1) ∨ (C = 13 ∧ c = 18 ∧ x = 1) := by
    have hCcases : C = 4 ∨ C = 13 := by omega
    have hxcases : x = 0 ∨ x = 1 := by omega
    rcases hxcases with hx0 | hx1
    · have hreverse : (c+r3)/10 = 0 := by
        simpa only [hx0,SevenColumn.carry] using hrev3
      have hcsmall : c < 10 := by omega
      have hvalue := hv3
      rw [hx0] at hvalue
      change C = (c+1)%10+3 at hvalue
      have hcne : c ≠ 9 := by
        intro heq
        rw [heq] at hvalue
        omega
      have hplus : c+1 < 10 := by omega
      rw [Nat.mod_eq_of_lt hplus] at hvalue
      exact Or.inl ⟨by omega,by omega,hx0⟩
    · have hreverse : (c+r3)/10 = 1 := by
        simpa only [hx1,SevenColumn.carry] using hrev3
      have hc9 : 9 ≤ c := by omega
      have hmod : (c+1)%10 = c-9 := by omega
      have hvalue := hv3
      rw [hx1] at hvalue
      change C = (c+1)%10+4 at hvalue
      rw [hmod] at hvalue
      rcases hCcases with hC4 | hC13
      · exact Or.inr (Or.inl ⟨hC4,by omega,hx1⟩)
      · exact Or.inr (Or.inr ⟨hC13,by omega,hx1⟩)
  obtain ⟨e,y,_s4,hs4,he,hybit,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨n,hn,hterminal⟩ := tail4.outer_carry
  have hce : (c = 0 ∧ (e = 9 ∨ e = 18)) ∨
      (c = 9 ∧ e = 18) ∨ (c = 18 ∧ e = 18) := by
    rcases hcx with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · have hEcases : E = 9 ∨ E = 18 := by omega
      have hycases : y = 0 ∨ y = 1 := by omega
      rcases hycases with hy0 | hy1
      · have hterminal' : (e+n)/10 = 0 := by
          simpa only [hy0,SevenColumn.carry] using hterminal
        have hesmall : e < 10 := by omega
        have hmod : e%10 = e := Nat.mod_eq_of_lt hesmall
        have hvalue := hv4
        rw [hy0] at hvalue
        change E = e%10 at hvalue
        rw [hmod] at hvalue
        exact Or.inl ⟨rfl,Or.inl (by omega)⟩
      · have hterminal' : (e+n)/10 = 1 := by
          simpa only [hy1,SevenColumn.carry] using hterminal
        have he9 : 9 ≤ e := by omega
        have hvalue := hv4
        rw [hy1] at hvalue
        change E = e%10+1 at hvalue
        have hene : e ≠ 9 := by
          intro heq
          rw [heq] at hvalue
          omega
        have he10 : 10 ≤ e := by omega
        have hmod : e%10 = e-10 := by omega
        rw [hmod] at hvalue
        exact Or.inl ⟨rfl,Or.inr (by omega)⟩
    · have hEcases : E = 9 ∨ E = 18 := by omega
      have hy1 : y = 1 := by
        have hreverse : (9+y)/10 = 1 := hy4
        omega
      have hterminal' : (e+n)/10 = 1 := by
        simpa only [hy1,SevenColumn.carry] using hterminal
      have he9 : 9 ≤ e := by omega
      have hmod : (e+1)%10 = e-9 := by omega
      have hvalue := hv4
      rw [hy1] at hvalue
      change E = (e+1)%10 at hvalue
      rw [hmod] at hvalue
      exact Or.inr (Or.inl ⟨rfl,by omega⟩)
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4 hterminal
      omega
  cases tail4
  rw [hs1,hs2,hs3,hs4]
  rcases hce with ⟨rfl,he⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases he with rfl | rfl <;> simp
  · simp
  · simp

theorem nongrowing_nine_nine_thirteen_cases
    (C E : Nat)
    (hcase : (C = 0 ∧ E = 9) ∨ (C = 0 ∧ E = 18) ∨
      (C = 9 ∧ E = 18) ∨ (C = 18 ∧ E = 18))
    (src : List Nat) (h : NoOverflow [9,9,13,C,E] src 0 0) :
    (∃ A B, src = [4,9,16,A,B]) ∨
      src = [4,14,16,4,9] ∨ src = [4,14,16,9,8] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨h0,hz0',hl0⟩ := nine_zero_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hl0,hz0'] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : (a1 = 9 ∧ z1 = 1) ∨ (a1 = 14 ∧ z1 = 1) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hl1 : SevenColumn.carry 9 0 = 0 := by decide
    rw [hl1] at tail1
    obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    have h2 : a2 = 16 ∧ z2 = 1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
    rcases h2 with ⟨rfl,rfl⟩
    obtain ⟨a3,z3,_r3,hs3,_ha3,_hz3,_hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨a4,z4,_r4,hs4,_ha4,_hz4,_hy4,_hv4,tail4⟩ := nongrowing_uncons tail3
    cases tail4
    exact Or.inl ⟨a3,a4,by rw [hs0,hs1,hs2,hs3,hs4,h0]⟩
  · have hl1 : SevenColumn.carry 14 0 = 1 := by decide
    rw [hl1] at tail1
    obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    have h2 : a2 = 16 ∧ z2 = 0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
    rcases h2 with ⟨rfl,rfl⟩
    have hl2 : SevenColumn.carry 16 1 = 1 := by decide
    rw [hl2] at tail2
    obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    have h3 : (C = 9 ∧ a3 = 4 ∧ z3 = 0) ∨
        (C = 9 ∧ a3 = 9 ∧ z3 = 0) ∨ (C = 18 ∧ a3 = 8 ∧ z3 = 1) := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    have h34 : (a3 = 4 ∧ a4 = 9) ∨ (a3 = 9 ∧ a4 = 8) := by
      rcases h3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
        omega
      · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
        omega
      · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
        omega
    cases tail4
    rw [hs0,hs1,hs2,hs3,hs4,h0]
    rcases h34 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

end Actual196FiveFamilyFinalF

#print axioms Actual196FiveFamilyFinalF.prefix_five
#print axioms Actual196FiveFamilyFinalF.image_five
#print axioms Actual196FiveFamilyFinalF.actual_nongrowing_five_relation
#print axioms Actual196FiveFamilyFinalF.growing_five_frame
#print axioms Actual196FiveFamilyFinalF.prefix_five_of_tail
#print axioms Actual196FiveFamilyFinalF.first_three_of_five
#print axioms Actual196FiveFamilyFinalF.first_four_of_five
#print axioms Actual196FiveFamilyFinalF.ng_sixteen_ten_fourteen_thirteen
#print axioms Actual196FiveFamilyFinalF.ng_eight_five_seven_six
#print axioms Actual196FiveFamilyFinalF.ng_four_two_thirteen_twelve
#print axioms Actual196FiveFamilyFinalF.ng_two_one_six_sixteen
#print axioms Actual196FiveFamilyFinalF.ng_ten_nine_three_four
#print axioms Actual196FiveFamilyFinalF.ng_ten_nine_three_thirteen
#print axioms Actual196FiveFamilyFinalF.ng_four_fourteen_sixteen_four
#print axioms Actual196FiveFamilyFinalF.ng_four_fourteen_sixteen_nine
#print axioms Actual196FiveFamilyFinalF.two_one_six_growing_impossible
#print axioms Actual196FiveFamilyFinalF.five_four_eleven_eleven_fifth_growing_impossible
#print axioms Actual196FiveFamilyFinalF.two_seven_eight_two_fifth_growing_impossible
#print axioms Actual196FiveFamilyFinalF.two_seven_eight_four_fifth_growing_impossible
#print axioms Actual196FiveFamilyFinalF.growing_one_zero_thirteen_seven_thirteen
#print axioms Actual196FiveFamilyFinalF.growing_ten_nine_three_cases
#print axioms Actual196FiveFamilyFinalF.nongrowing_nine_nine_thirteen_cases
