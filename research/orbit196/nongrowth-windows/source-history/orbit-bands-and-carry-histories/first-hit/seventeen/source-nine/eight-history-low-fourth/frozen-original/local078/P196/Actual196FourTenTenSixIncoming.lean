import P196.Actual196ThirteenFifteenThirteenObstruction
import P196.Actual196TwoFiveFiveSeventeenObstruction

/-!
The SAME actual [4,10,10,6,11,14] row is forced growing. Its six-column
reflection derives width at least11 before any earlier actual step.
The chosen growing predecessor, full map, original scalar tail and all five
new source bits are retained. Only the simultaneous p=q=1 arm is excluded.
-/
namespace Actual196FourTenTenSixIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196ThirteenFifteenThirteenObstruction
open Actual196TwoFiveFiveSeventeenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem four_ten_ten_six_width
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [4,10,10,6,11,14]) :
    11 ≤ L := by
  by_cases hlarge : 11 ≤ L
  · exact hlarge
  · have ha := canonical_admissible _ _ _ hd
    have hmirror := ha.2.2.2.1 5 (by omega)
    have h0 : columnSum d L 0=4 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h1 : columnSum d L 1=10 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 : columnSum d L 2=10 := congrArg (fun s : List Nat => s.getD 2 0) hp
    have h3 : columnSum d L 3=6 := congrArg (fun s : List Nat => s.getD 3 0) hp
    have h4 : columnSum d L 4=11 := congrArg (fun s : List Nat => s.getD 4 0) hp
    have h5 : columnSum d L 5=14 := congrArg (fun s : List Nat => s.getD 5 0) hp
    have hcases : L=6 ∨ L=7 ∨ L=8 ∨ L=9 ∨ L=10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceSub,h0,h1,h2,h3,h4,h5] at hmirror <;> omega

private theorem four_ten_ten_six_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,10,10,6,11,14] s 0 0) :
    s = [2,5,5,3,5,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=2 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=5 ∧ z1=0 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=5 ∧ z2=0 ∧ SevenColumn.carry a2 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  rw [hf2.2.2,hf2.2.1] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hf3 : a3=3 ∧ z3=0 ∧ SevenColumn.carry a3 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3 ⊢
    omega
  rw [hf3.2.2,hf3.2.1] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hf4 : a4=5 ∧ z4=1 ∧ SevenColumn.carry a4 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 he4 ⊢
    omega
  rw [hf4.2.2,hf4.2.1] at tail4
  obtain ⟨a5,z5,_s6,hs5,ha5,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hf5 : a5=17 ∧ z5=0 ∧ SevenColumn.carry a5 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy5 he5 ⊢
    omega
  cases tail5
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hf0.1,hf1.1,hf2.1,hf3.1,hf4.1,hf5.1]

private theorem eleven_after_two_frame
    (r G z m : Nat) (hr : r<2) (hG : G<19) (hz : z<2) (hm : m<2)
    (hy : SevenColumn.carry (2+9*r) z=r)
    (he : 11=SevenColumn.lowDigit G r+SevenColumn.lowDigit (2+9*r) z)
    (hrev : SevenColumn.carry G m=z) :
    r≤z ∧ G=9+9*z ∧ SevenColumn.carry G r=z := by
  have _retained_hy := hy
  have hrCases : r=0 ∨ r=1 := by omega
  have hzCases : z=0 ∨ z=1 := by omega
  have hmCases : m=0 ∨ m=1 := by omega
  rcases hrCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    rcases hmCases with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
      Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;> omega

private theorem four_ten_ten_six_growing_source
    (s : List Nat) (h : OverflowTail [10,10,6,11,14] s 13 1 1) :
    ∃ p q r z n, p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧ n<2 ∧ r≤z ∧ n≤z ∧
      s=[6+9*p,4+9*q,2+9*r,9+9*z,5+9*n] := by
  obtain ⟨a,p,_s1,hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨u0,hu0,hr0⟩ := tail0.outer_carry
  obtain ⟨haEq,haLow⟩ := growing_source_balance 4 6 1 a p u0
    (by decide) (by decide) (by decide) ha hp hu0 hy0 he0 hr0
  rw [haLow,haEq] at tail0
  obtain ⟨b,q,_s2,hs1,hb,hq,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨u1,hu1,hr1⟩ := tail1.outer_carry
  obtain ⟨hbEq,hbLow⟩ := growing_source_balance 6 4 p b q u1
    (by decide) (by decide) hp hb hq hu1 hy1 he1 hr1
  rw [hbLow,hbEq] at tail1
  obtain ⟨c,r,_s3,hs2,hc,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨u2,hu2,hr2⟩ := tail2.outer_carry
  obtain ⟨hcEq,hcLow⟩ := growing_source_balance 4 2 q c r u2
    (by decide) (by decide) hq hc hr hu2 hy2 he2 hr2
  rw [hcLow,hcEq] at tail2
  obtain ⟨d,z,_s4,hs3,hd,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨u3,hu3,hr3⟩ := tail3.outer_carry
  obtain ⟨hrz,hdEq,hdLow⟩ := eleven_after_two_frame r d z u3 hr hd hz hu3 hy3 he3 hr3
  rw [hdLow,hdEq] at tail3
  obtain ⟨e,n,_s5,hs4,he,hn,hy4,he4,tail4⟩ := overflow_uncons tail3
  obtain ⟨u4,hu4,hr4⟩ := tail4.outer_carry
  obtain ⟨heEq,_heLow⟩ := growing_source_balance 9 5 z e n u4
    (by decide) (by decide) hz he hn hu4 hy4 he4 hr4
  have hnz : n≤z := by
    by_cases hz0 : z=0
    · rw [hz0] at hy4
      simp only [SevenColumn.carry,Nat.mul_zero,Nat.add_zero] at hy4
      omega
    · omega
  cases tail4
  refine ⟨p,q,r,z,n,hp,hq,hr,hz,hn,hrz,hnz,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,haEq,hbEq,hcEq,hdEq,heEq]

def FourTenTenSixGrowingSource (t L : Nat) (d : Nat → Nat) : Prop :=
  11≤L ∧
  ∃ e K p q r z n,
    Canonical (orbit 196 (t-1)) e K ∧ 10≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧ n<2 ∧ r≤z ∧ n≤z ∧
    (p=0 ∨ q=0) ∧
    wordPrefix (columnSum e K) 6=[13,6+9*p,4+9*q,2+9*r,9+9*z,5+9*n] ∧
    OverflowTail [10,10,6,11,14] (segment (columnSum e K) 1 5) 13 1 1

theorem actual_four_ten_ten_six_growing_source
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,10,10,6,11,14]) :
    FourTenTenSixGrowingSource t L d := by
  have hL11 := four_ten_ten_six_width t L d hL hd hp
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let a := columnSum e K
  have ha : Admissible K a := canonical_admissible _ _ _ he
  change nextWidth a K=L at hw
  have hmax : L≤K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip : wordPrefix (nextColumns a K) 6=[4,10,10,6,11,14] := by
    have heq : wordPrefix (nextColumns a K) 6=wordPrefix (columnSum d L) 6 := by
      change [nextColumns a K 0,nextColumns a K 1,nextColumns a K 2,
        nextColumns a K 3,nextColumns a K 4,nextColumns a K 5]=
        [columnSum d L 0,columnSum d L 1,columnSum d L 2,
          columnSum d L 3,columnSum d L 4,columnSum d L 5]
      rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
        hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
    exact heq.trans hp
  have hg : DecimalDigits.carry a K=1 := by
    have hbit := DecimalDigits.carry_bounded a K ha.2.2.1 K (by omega)
    by_cases hn : DecimalDigits.carry a K=0
    · have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
      have hno := nongrowing_prefix a K 6 [4,10,10,6,11,14] ha (by omega) hn hip
      have hs := four_ten_ten_six_nongrowing_source _ hno
      exact False.elim (actual_two_five_five_seventeen_impossible
        (t-1) K e (by omega) he hs)
    · omega
  have hKL : K+1=L := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hw
  obtain ⟨hfirst,htail⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_prefix_frame
      4 [10,10,6,11,14] a K ha (by change 6≤K; omega) hg hip
  change a 0=13 at hfirst
  change OverflowTail [10,10,6,11,14] (segment a 1 5) 13 1 1 at htail
  obtain ⟨p,q,r,z,n,hpBit,hqBit,hr,hz,hn,hrz,hnz,hs⟩ :=
    four_ten_ten_six_growing_source _ htail
  have hpre : wordPrefix a 6=[13,6+9*p,4+9*q,2+9*r,9+9*z,5+9*n] := by
    change [a 1,a 2,a 3,a 4,a 5]=[6+9*p,4+9*q,2+9*r,9+9*z,5+9*n] at hs
    change a 0 :: [a 1,a 2,a 3,a 4,a 5]=
      [13,6+9*p,4+9*q,2+9*r,9+9*z,5+9*n]
    rw [hfirst]
    exact congrArg (List.cons 13) hs
  have hnotBoth : p=0 ∨ q=0 := by
    by_cases hp0 : p=0
    · exact Or.inl hp0
    · by_cases hq0 : q=0
      · exact Or.inr hq0
      · have hp1 : p=1 := by omega
        have hq1 : q=1 := by omega
        have h1 : a 1=6+9*p := congrArg (fun s : List Nat => s.getD 1 0) hpre
        have h2 : a 2=4+9*q := congrArg (fun s : List Nat => s.getD 2 0) hpre
        have hpre3 : wordPrefix a 3=[13,15,13] := by
          change [a 0,a 1,a 2]=[13,15,13]
          rw [hfirst,h1,h2,hp1,hq1]
        exact False.elim (actual_thirteen_fifteen_thirteen_impossible
          (t-1) K e (by omega) he hpre3)
  exact ⟨hL11,e,K,p,q,r,z,n,he,by omega,hKL,hw,hcols,hg,
    hpBit,hqBit,hr,hz,hn,hrz,hnz,hnotBoth,hpre,htail⟩

#print axioms actual_four_ten_ten_six_growing_source

end Actual196FourTenTenSixIncoming
