import P196.Actual196ThreeFourNineEightGrowingBalances
import P196.Actual196ThreeFourNineEightNongrowingBalances
import P196.Actual196ThreeTwoObstruction
import P196.Actual196FourteenSourceEighteenZeroReturn

/-!
A seven-step SAME-history return for actual [3,4,9,8,W], 1<=W<=8.
The fifth equations remove the zero-fourth source and force W=8 in the
source-nine alternative. The final two steps reuse the accepted
TenEighteenToFourteenHistory without rebuilding its proof.
All canonical witnesses, maps, widths and carry-constructor relations remain.
Source-only preparation. Root owns native acceptance.
-/
namespace Actual196ThreeFourNineEightReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FiveFamilyFinalF

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem ng_three_four_nine_eight_first_two
    (W : Nat) (src : List Nat)
    (h : NoOverflow [3,4,9,8,W] src 0 0) :
    ∃ A B C, src = [1,12,A,B,C] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique
    3 a0 0 0 z0 (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique
    4 a1 0 1 z1 (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  obtain ⟨A,_z2,_s3,hs2,_ha2,_hz2,_hy2,_hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨B,_z3,_s4,hs3,_ha3,_hz3,_hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨C,_z4,_s5,hs4,_ha4,_hz4,_hy4,_hv4,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  exact ⟨A,B,C,by rw [hs0,hs1,hs2,hs3,hs4,h0,h1]⟩

/-- The five-column analogue of the accepted four-column SAME-step record. -/
def SameNongrowingFiveStep
    (t L : Nat) (d e : Nat → Nat) (K : Nat) (p s : List Nat) : Prop :=
  Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum d L) 5 = p ∧
    wordPrefix (columnSum e K) 5 = s ∧
    NoOverflow p (wordPrefix (columnSum e K) 5) 0 0

def ThreeFourNineEightReturnHistory
    (t L W : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7 ≤ L ∧ 1 ≤ W ∧ W ≤ 8 ∧
    wordPrefix (columnSum d L) 5 = [3,4,9,8,W] ∧ W = 8 ∧
  ∃ e1 K1, Canonical (orbit 196 (t-1)) e1 K1 ∧ K1+1 = L ∧ 6 ≤ K1 ∧
    nextWidth (columnSum e1 K1) K1 = L ∧
    (∀ i, i < L → nextColumns (columnSum e1 K1) K1 i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e1 K1) K1 = 1 ∧
    wordPrefix (columnSum e1 K1) 5 = [12,1,17,9,17] ∧
    OverflowTail [4,9,8,W] (segment (columnSum e1 K1) 1 4) 12 1 1 ∧
  ∃ e2 K2, SameNongrowingFiveStep (t-1) K1 e1 e2 K2
    [12,1,17,9,17] [6,0,18,14,8] ∧
  ∃ e3 K3, SameNongrowingFiveStep ((t-1)-1) K2 e2 e3 K3
    [6,0,18,14,8] [3,0,9,7,4] ∧
  ∃ e4 K4, SameNongrowingFiveStep (((t-1)-1)-1) K3 e3 e4 K4
    [3,0,9,7,4] [1,10,9,3,2] ∧
  ∃ e5 K5, Canonical (orbit 196 (((((t-1)-1)-1)-1)-1)) e5 K5 ∧
    K5+1 = K4 ∧ 7 ≤ K5 ∧
    nextWidth (columnSum e5 K5) K5 = K4 ∧
    (∀ i, i < K4 → nextColumns (columnSum e5 K5) K5 i = columnSum e4 K4 i) ∧
    DecimalDigits.carry (columnSum e5 K5) K5 = 1 ∧
    OverflowTail [10,9,3,2] (segment (columnSum e5 K5) 1 4) 10 1 1 ∧
  ∃ u, u < 2 ∧ wordPrefix (columnSum e5 K5) 5 = [10,18,9*u,12,9] ∧
    TenEighteenToFourteenHistory (((((t-1)-1)-1)-1)-1) K5 1 u 1 e5

theorem actual_three_four_nine_eight_return_history
    (t L W : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hW1 : 1 ≤ W) (hW8 : W ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [3,4,9,8,W]) :
    ThreeFourNineEightReturnHistory t L W d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e1,K1,he1,hw1,hmap1⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q1 := columnSum e1 K1
  have ha1 : Admissible K1 q1 := canonical_admissible _ _ _ he1
  change nextWidth q1 K1 = L at hw1
  have hmax1 : nextWidth q1 K1 ≤ K1+1 := by
    unfold nextWidth
    split <;> omega
  have hK1 : 6 ≤ K1 := by omega
  have hip1 := (image_five q1 K1 L d (by omega) hmap1).trans hp
  have ho1 : DecimalDigits.carry q1 K1 = 1 := by
    by_cases hz : DecimalDigits.carry q1 K1 = 0
    · have hKL : K1 = L := by simpa [nextWidth,hz] using hw1
      have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
        q1 K1 5 [3,4,9,8,W] ha1 (by omega) hz hip1
      obtain ⟨A,B,C,hs⟩ := ng_three_four_nine_eight_first_two W _ hno
      have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
      change columnSum e1 K1 0 = 1 at h0
      change columnSum e1 K1 1 = 12 at h1
      have ht1 := actual_width_four_positive (t-1) K1 e1 (by omega) he1
      exact False.elim
        (Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
          (t-1) K1 e1 ht1 (by omega) he1 h0 (by omega))
    · have hbit := DecimalDigits.carry_bounded q1 K1 ha1.2.2.1 K1 (Nat.le_refl K1)
      omega
  have hK1L : K1+1 = L := by simpa [nextWidth,ho1] using hw1
  obtain ⟨hzero1,htail1⟩ := growing_five_frame 3 4 9 8 W q1 K1 ha1 (by omega) ho1 hip1
  change q1 0 = 12 at hzero1
  change OverflowTail [4,9,8,W] (segment q1 1 4) 12 1 1 at htail1
  obtain ⟨p,b,c,n,hpbit,hb,hc,hn,hcb,hcn,hs1⟩ :=
    growing_three_four_nine_eight_source W hW1 hW8 _ htail1
  have hp1 := prefix_five_of_tail q1 12 (1+9*p) (8+9*b) (9*c) (W+9*n) hzero1 hs1
  obtain ⟨e2,K2,he2,hK2K1,hw2,hmap2,ho2,hno2⟩ :=
    actual_nongrowing_five_relation (t-1) K1 12 (1+9*p) (8+9*b) (9*c) (W+9*n)
      e1 hK1 he1 hp1 (by
        intro q K ha _hK hip
        have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
        change nextColumns q K 0 = 12 at hhead
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  have hp0 : p = 0 := by
    by_cases hzero : p = 0
    · exact hzero
    · have hp1bit : p = 1 := by omega
      have hno : NoOverflow [12,10,8+9*b,9*c,W+9*n] (wordPrefix (columnSum e2 K2) 5) 0 0 := by
        simpa only [hp1bit,Nat.mul_one] using hno2
      obtain ⟨D,E,hs⟩ := ng_twelve_ten_eight_plus_source b (9*c) (W+9*n) hb _ hno
      have hshort := first_three_of_five (columnSum e2 K2) 6 5 (4+4*b) D E hs
      have hhist := Actual196TwoFourteenOuterOneZero.actual_six_five_growing_history
        ((t-1)-1) K2 (4+4*b) e2 (by omega) he2 hshort
      have hhigh := hhist.2.2.2.1
      omega
  have hb1 : b = 1 := by
    by_cases hone : b = 1
    · exact hone
    · have hb0 : b = 0 := by omega
      have hc0 : c = 0 := by omega
      have hno : NoOverflow [12,1,8,0,W+9*n] (wordPrefix (columnSum e2 K2) 5) 0 0 := by
        simpa only [hp0,hb0,hc0,Nat.mul_zero,Nat.add_zero] using hno2
      exact False.elim (ng_twelve_one_eight_zero_impossible (W+9*n) _ hno)
  have hp1' : wordPrefix q1 5 = [12,1,17,9*c,W+9*n] := by
    simpa only [hp0,hb1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hp1
  have hno2' : NoOverflow [12,1,17,9*c,W+9*n] (wordPrefix (columnSum e2 K2) 5) 0 0 := by
    simpa only [hp0,hb1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hno2
  obtain ⟨G,a5,hG,ha5,hp2,hGc,hF⟩ :=
    ng_twelve_one_seventeen_nine_source c (W+9*n) hc _ hno2'
  obtain ⟨e3,K3,he3,hK3K2,hw3,hmap3,ho3,hno3⟩ :=
    actual_nongrowing_five_relation ((t-1)-1) K2 6 0 18 (9+5*c) G
      e2 (by omega) he2 hp2 (by
        intro q K ha hK hip
        exact mode_small_zero_four 6 18 (9+5*c) (Or.inr rfl) q K ha (by omega)
          (first_four_of_five (nextColumns q K) 6 0 18 (9+5*c) G hip))
  obtain ⟨H,b5,hH,hb5,hp3,hHc,hGval⟩ :=
    ng_six_zero_eighteen_nine_source c G hc _ hno3
  obtain ⟨e4,K4,he4,hK4K3,hw4,hmap4,ho4,hno4⟩ :=
    actual_nongrowing_five_relation (((t-1)-1)-1) K3 3 0 9 (4+3*c) H
      e3 (by omega) he3 hp3 (by
        intro q K ha hK hip
        exact mode_small_zero_four 3 9 (4+3*c) (Or.inl rfl) q K ha (by omega)
          (first_four_of_five (nextColumns q K) 3 0 9 (4+3*c) H hip))
  have hcases := ng_three_zero_nine_four_plus_source c H hc _ hno4
  have hlast : ∃ J e5, J < 19 ∧ e5 < 2 ∧
      wordPrefix (columnSum e4 K4) 5 = [1,10,9,1+2*c,J] ∧
      SevenColumn.carry J e5 = 1-c ∧ H = lowDigit J 0 + lowDigit J e5 := by
    rcases hcases with hsmall | hlarge
    · obtain ⟨D,J,hs⟩ := hsmall
      have hshort := first_three_of_five (columnSum e4 K4) 1 10 4 D J hs
      exact False.elim (actual_one_ten_small_impossible ((((t-1)-1)-1)-1) K4 4 e4
        (by omega) (by decide) he4 hshort)
    · exact hlarge
  obtain ⟨J,c5,hJ,hc5,hp4,hJc,hHval⟩ := hlast
  have hhead4 := congrArg (fun xs : List Nat => xs.headD 0) hp4
  change columnSum e4 K4 0 = 1 at hhead4
  have ht4 := actual_width_four_positive ((((t-1)-1)-1)-1) K4 e4 (by omega) he4
  obtain ⟨e5,K5,he5,hw5,hmap5,ho5⟩ :=
    actual_head_one_growing_predecessor ((((t-1)-1)-1)-1) K4 e4 ht4 (by omega) he4 hhead4
  let q5 := columnSum e5 K5
  have ha5row : Admissible K5 q5 := canonical_admissible _ _ _ he5
  change nextWidth q5 K5 = K4 at hw5
  change DecimalDigits.carry q5 K5 = 1 at ho5
  have hK5K4 : K5+1 = K4 := by simpa [nextWidth,ho5] using hw5
  have hip5 := (image_five q5 K5 K4 e4 (by omega) hmap5).trans hp4
  obtain ⟨hzero5,htail5⟩ := growing_five_frame 1 10 9 (1+2*c) J
    q5 K5 ha5row (by omega) ho5 hip5
  change q5 0 = 10 at hzero5
  change OverflowTail [10,9,1+2*c,J] (segment q5 1 4) 10 1 1 at htail5
  have hc1 : c = 1 := by
    by_cases hc0 : c = 0
    · have hJ17 := fifth_zero_chain_lower W n G H J a5 b5 c5 hW1 hW8 hn hG hH hJ
        ha5 hb5 hc5 (by simpa only [hc0,Nat.sub_zero] using hGc) hF
        (by simpa only [hc0,Nat.sub_zero] using hHc) hGval
        (by simpa only [hc0,Nat.sub_zero] using hJc) hHval
      have htail : OverflowTail [10,9,1,J] (segment q5 1 4) 10 1 1 := by
        simpa only [hc0,Nat.mul_zero,Nat.add_zero] using htail5
      exact False.elim (growing_one_ten_nine_one_high_impossible J (by omega) _ htail)
    · omega
  have hn1 : n = 1 := by omega
  have hbounds := fifth_one_chain_bounds W G H J a5 b5 c5 hW1 hW8 hG hH hJ ha5 hb5 hc5
    (by simpa only [hc1,Nat.sub_self] using hGc)
    (by simpa only [hn1,Nat.mul_one] using hF)
    (by simpa only [hc1,Nat.sub_self] using hHc) hGval
    (by simpa only [hc1,Nat.sub_self] using hJc) hHval
  have htail5' : OverflowTail [10,9,3,J] (segment q5 1 4) 10 1 1 := by
    simpa only [hc1,Nat.mul_one] using htail5
  obtain ⟨hJ2,u,hu,hs5⟩ := growing_one_ten_nine_three_small_source J hbounds.2.2.1 _ htail5'
  obtain ⟨hW8eq,hG8,hH4,_ha0,_hb0,_hc0⟩ := hbounds.2.2.2 hJ2
  have hp5 := prefix_five_of_tail q5 10 18 (9*u) 12 9 hzero5 hs5
  have hK5six : 6 ≤ K5 := by
    by_cases h6 : 6 ≤ K5
    · exact h6
    · have hK5eq : K5 = 5 := by omega
      have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp5
      change q5 4 = 9 at h4
      have hsym := ha5row.2.2.2.1 0 (by omega)
      have hindex : K5-1-0 = 4 := by omega
      rw [hindex,hzero5,h4] at hsym
      omega
  have hp5four : wordPrefix q5 4 = [10,18,9*u,2+1+9*1] := by
    simpa only [Nat.mul_one] using
      (first_four_of_five q5 10 18 (9*u) 12 9 hp5)
  have hK5seven := ten_eighteen_family_width K5 1 u 1 q5 hK5six
    (by decide) hu (by decide) ha5row hp5four
  have hreturn := actual_ten_eighteen_to_fourteen
    (((((t-1)-1)-1)-1)-1) K5 1 u 1 e5 hK5seven
    (by decide) hu (by decide) (by omega) he5 hp5four
  have hp1fixed : wordPrefix (columnSum e1 K1) 5 = [12,1,17,9,17] := by
    simpa only [hc1,hn1,hW8eq,Nat.mul_one] using hp1'
  have hp2fixed : wordPrefix (columnSum e2 K2) 5 = [6,0,18,14,8] := by
    simpa only [hc1,hG8,Nat.mul_one] using hp2
  have hp3fixed : wordPrefix (columnSum e3 K3) 5 = [3,0,9,7,4] := by
    simpa only [hc1,hH4,Nat.mul_one] using hp3
  have hp4fixed : wordPrefix (columnSum e4 K4) 5 = [1,10,9,3,2] := by
    simpa only [hc1,hJ2,Nat.mul_one] using hp4
  have hno2fixed : NoOverflow [12,1,17,9,17] (wordPrefix (columnSum e2 K2) 5) 0 0 := by
    simpa only [hc1,hn1,hW8eq,Nat.mul_one] using hno2'
  have hno3fixed : NoOverflow [6,0,18,14,8] (wordPrefix (columnSum e3 K3) 5) 0 0 := by
    simpa only [hc1,hG8,Nat.mul_one] using hno3
  have hno4fixed : NoOverflow [3,0,9,7,4] (wordPrefix (columnSum e4 K4) 5) 0 0 := by
    simpa only [hc1,hH4,Nat.mul_one] using hno4
  have htail5fixed : OverflowTail [10,9,3,2] (segment (columnSum e5 K5) 1 4) 10 1 1 := by
    simpa only [hJ2] using htail5'
  exact ⟨hd,hL,hW1,hW8,hp,hW8eq,
    e1,K1,he1,hK1L,hK1,hw1,hmap1,ho1,hp1fixed,htail1,
    e2,K2,⟨he2,hK2K1,hw2,hmap2,ho2,hp1fixed,hp2fixed,hno2fixed⟩,
    e3,K3,⟨he3,hK3K2,hw3,hmap3,ho3,hp2fixed,hp3fixed,hno3fixed⟩,
    e4,K4,⟨he4,hK4K3,hw4,hmap4,ho4,hp3fixed,hp4fixed,hno4fixed⟩,
    e5,K5,he5,hK5K4,hK5seven,hw5,hmap5,ho5,htail5fixed,u,hu,hp5,hreturn⟩

theorem three_four_nine_eight_return_endpoint
    (t L W : Nat) (d : Nat → Nat)
    (history : ThreeFourNineEightReturnHistory t L W d) :
    W = 8 ∧ ∃ e K, Canonical (orbit 196 (t-7)) e K ∧ K+2 = L ∧ 8 ≤ K ∧
      t-7 < t ∧ K < L ∧ wordPrefix (columnSum e K) 4 = [2,14,11,17] := by
  obtain ⟨_hd,_hL,_hW1,_hW8,_hp,hW8,
    e1,K1,_he1,hK1L,_hK1,_hw1,_hmap1,_ho1,_hp1,_htail1,
    e2,K2,hstep2,e3,K3,hstep3,e4,K4,hstep4,
    e5,K5,_he5,hK5K4,_hK5,_hw5,_hmap5,_ho5,_htail5,u,_hu,_hp5,hreturn⟩ := history
  have hK2K1 := hstep2.2.1
  have hK3K2 := hstep3.2.1
  have hK4K3 := hstep4.2.1
  obtain ⟨_hu1,_hv1,hK5eight,e6,K6,hstep6,e7,K7,hstep7⟩ := hreturn
  have hK6K5 := hstep6.2.1
  have hK7K6 := hstep7.2.1
  have htime : (((((((t-1)-1)-1)-1)-1)-1)-1) = t-7 := by omega
  have he7 : Canonical (orbit 196 (t-7)) e7 K7 := by
    simpa only [htime] using hstep7.1
  have ht7 := actual_width_four_positive (t-7) K7 e7 (by omega) he7
  exact ⟨hW8,e7,K7,he7,by omega,by omega,by omega,by omega,hstep7.2.2.2.2.2.2.1⟩

end Actual196ThreeFourNineEightReturn

#print axioms Actual196ThreeFourNineEightReturn.actual_three_four_nine_eight_return_history
#print axioms Actual196ThreeFourNineEightReturn.three_four_nine_eight_return_endpoint
