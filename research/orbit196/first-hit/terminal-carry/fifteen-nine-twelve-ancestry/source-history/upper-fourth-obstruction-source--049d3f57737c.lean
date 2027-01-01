import Lean
import P196.Actual196FifteenNineTwelveSixIncoming
import P196.Actual196FirstFamilyZeroSixthUpperHead

/-! Eliminate the upper fourth bit in the SAME zero-sixth history.
The nongrowing seventh coefficient is at most3, while the actual growing
predecessor forces at least7. The width7 boundary is handled by symmetry. -/
namespace Actual196FifteenNineTwelveUpperFourthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FifteenNineTwelveIncoming
open Actual196FifteenNineTwelveSixIncoming
open Actual196FirstFamilyZeroSixthUpperHead

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_upper_seventh_bound
    (Z : Nat) (hZ2 : 2≤Z) (hZ7 : Z≤7) (s : List Nat)
    (h : NoOverflow [15,9,12,14,10,9,Z] s 0 0)
    (hp6 : s.take 6=[7,14,15,16,14,14]) :
    ∃ V, V≤3 ∧ s=[7,14,15,16,14,14,V] := by
  obtain ⟨A0,z0,s1,hs0,_hA0,_hz0,_hy0,he0,tail0⟩ := nongrowing_uncons h
  have ha0 : A0=7 := by
    rw [hs0] at hp6
    exact congrArg (fun xs : List Nat => xs.getD 0 0) hp6
  have hc0 : SevenColumn.carry A0 0=0 := by
    rw [ha0]
    all_goals decide +kernel
  have hz0 : z0=1 := by
    simp only [ha0,SevenColumn.lowDigit] at he0
    omega
  rw [hc0,hz0] at tail0
  obtain ⟨A1,z1,s2,hs1,_hA1,_hz1,_hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have ha1 : A1=14 := by
    rw [hs0,hs1] at hp6
    exact congrArg (fun xs : List Nat => xs.getD 1 0) hp6
  have hc1 : SevenColumn.carry A1 0=1 := by
    rw [ha1]
    all_goals decide +kernel
  have hz1 : z1=1 := by
    simp only [ha1,SevenColumn.lowDigit] at he1
    omega
  rw [hc1,hz1] at tail1
  obtain ⟨A2,z2,s3,hs2,_hA2,_hz2,_hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have ha2 : A2=15 := by
    rw [hs0,hs1,hs2] at hp6
    exact congrArg (fun xs : List Nat => xs.getD 2 0) hp6
  have hc2 : SevenColumn.carry A2 1=1 := by
    rw [ha2]
    all_goals decide +kernel
  have hz2 : z2=1 := by
    simp only [ha2,SevenColumn.lowDigit] at he2
    omega
  rw [hc2,hz2] at tail2
  obtain ⟨A3,z3,s4,hs3,_hA3,_hz3,_hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have ha3 : A3=16 := by
    rw [hs0,hs1,hs2,hs3] at hp6
    exact congrArg (fun xs : List Nat => xs.getD 3 0) hp6
  have hc3 : SevenColumn.carry A3 1=1 := by
    rw [ha3]
    all_goals decide +kernel
  have hz3 : z3=1 := by
    simp only [ha3,SevenColumn.lowDigit] at he3
    omega
  rw [hc3,hz3] at tail3
  obtain ⟨A4,z4,s5,hs4,_hA4,_hz4,_hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have ha4 : A4=14 := by
    rw [hs0,hs1,hs2,hs3,hs4] at hp6
    exact congrArg (fun xs : List Nat => xs.getD 4 0) hp6
  have hc4 : SevenColumn.carry A4 1=1 := by
    rw [ha4]
    all_goals decide +kernel
  have hz4 : z4=1 := by
    simp only [ha4,SevenColumn.lowDigit] at he4
    omega
  rw [hc4,hz4] at tail4
  obtain ⟨A5,z5,s6,hs5,_hA5,_hz5,_hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have ha5 : A5=14 := by
    rw [hs0,hs1,hs2,hs3,hs4,hs5] at hp6
    exact congrArg (fun xs : List Nat => xs.getD 5 0) hp6
  have hc5 : SevenColumn.carry A5 1=1 := by
    rw [ha5]
    all_goals decide +kernel
  have hz5 : z5=0 := by
    simp only [ha5,SevenColumn.lowDigit] at he5
    omega
  rw [hc5,hz5] at tail5
  obtain ⟨V,z6,s7,hs6,hV,hz6,hy6,he6,tail6⟩ := nongrowing_uncons tail5
  have hform := nongrowing_inverse_unique Z V 1 0 z6
    (by omega) (by omega) (by omega) hV (by decide) hz6 hy6 he6
  have hbound : V≤3 := by omega
  have hs7 : s7=[] := by cases tail6 <;> rfl
  refine ⟨V,hbound,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7,ha0,ha1,ha2,ha3,ha4,ha5]

private theorem growing_upper_seventh_bound
    (V : Nat) (s : List Nat)
    (h : OverflowTail [14,15,16,14,14,V] s 16 1 1) : 7≤V := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 7 7 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.1] at hy1
  rw [h0.2,h0.1] at he1
  rw [h0.2] at tail1
  obtain ⟨C,c,_s3,_hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 7 8 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [h1.1] at hy2
  rw [h1.2,h1.1] at he2
  rw [h1.2] at tail2
  obtain ⟨D,d,_s4,_hs3,hD,hd,hy3,he3,tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 8 8 b C c d
    (by decide) (by decide) hb hC hc hd hy2 he2 hy3
  rw [h2.1] at hy3
  rw [h2.2,h2.1] at he3
  rw [h2.2] at tail3
  obtain ⟨E,e,_s5,_hs4,hE,he,hy4,he4,tail4⟩ := overflow_uncons tail3
  have h3 := growing_source_balance 8 6 c D d e
    (by decide) (by decide) hc hD hd he hy3 he3 hy4
  rw [h3.1] at hy4
  rw [h3.2,h3.1] at he4
  rw [h3.2] at tail4
  obtain ⟨F,f,_s6,_hs5,_hF,hf,hy5,he5,_tail5⟩ := overflow_uncons tail4
  have h4 := growing_source_balance 6 8 d E e f
    (by decide) (by decide) hd hE he hf hy4 he4 hy5
  rw [h4.1] at hy5
  rw [h4.2,h4.1] at he5
  have hbound := growing_output_bounds 8 e V F f he hf hy5 he5
  omega

private theorem image_seven
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 7=wordPrefix (columnSum d L) 7 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,nextColumns q K 6]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
    hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),hmap 6 (by omega)]

theorem actual_fifteen_nine_twelve_fourteen_small_seventh_impossible
    (t L Z : Nat) (d : Nat → Nat) (hL : 7≤L) (hZ2 : 2≤Z) (hZ7 : Z≤7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[15,9,12,14,10,9,Z]) : False := by
  let q0 := columnSum d L
  have ha0 : Admissible L q0 := canonical_admissible _ _ _ hd
  have hwide : 8≤L := by
    by_cases hL7 : L=7
    · have hsym := ha0.2.2.2.1 0 (by omega)
      have hidx : L-1-0=6 := by omega
      rw [hidx] at hsym
      have hfirst := congrArg (fun xs : List Nat => xs.getD 0 0) hp
      have hlast := congrArg (fun xs : List Nat => xs.getD 6 0) hp
      change q0 0=15 at hfirst
      change q0 6=Z at hlast
      omega
    · omega
  have hp6 := congrArg (fun xs : List Nat => xs.take 6) hp
  change wordPrefix (columnSum d L) 6=[15,9,12,5+9*1,10,9] at hp6
  have old := actual_fifteen_nine_twelve_six_history t L 1 d hL (by decide) hd hp6
  obtain ⟨e,K,f,J,a,b,he,hKL,_hK7,hf,hJK,_hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,_ha,_hb,
    hfPrefix,_heAge,_hfAge⟩ := old.2.2.2.2
  let q := columnSum e K
  have hqa : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_seven q K L d hL heMap).trans hp
  have hno := nongrowing_prefix q K 7 [15,9,12,14,10,9,Z]
    hqa (by omega) heMode hip
  have hs6 : (wordPrefix q 7).take 6=[7,14,15,16,14,14] := by
    change wordPrefix q 6=[7,14,15,16,14,14]
    simpa only [Nat.mul_one] using hePrefix
  obtain ⟨V,hV3,hq7⟩ := nongrowing_upper_seventh_bound Z hZ2 hZ7 _ hno hs6
  let p := columnSum f J
  have hpa : Admissible J p := canonical_admissible _ _ _ hf
  have hipG := (image_seven p J K e (by omega) hfMap).trans hq7
  have htail := actual_overflowTail p J 1 6 hpa (by decide) (by omega) hfMode
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hfMode] at htail
  change OverflowTail (segment (nextColumns p J) 1 6) (segment p 1 6)
    (p 0) (SevenColumn.carry (p 0) 0) 1 at htail
  have hhead : p 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) hfPrefix
  have hrest := congrArg List.tail hipG
  change segment (nextColumns p J) 1 6=[14,15,16,14,14,V] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide
  rw [hrest,hhead,hlow] at htail
  have hV7 := growing_upper_seventh_bound V _ htail
  omega

def LowerFourthZeroSixthHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  UpperHeadZeroSixthHistory t L T d ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 7=[15,9,12,5,10,9,T-10] ∧
    OverflowTail [6,3,8,6,0,T] (segment (columnSum e K) 1 6) 15 1 1 ∧
    FifteenNineTwelveSixActualHistory (t-1) K 0 e ∧ t-1<t

theorem refine_zero_sixth_lower_fourth
    (t L T : Nat) (d : Nat → Nat)
    (old : UpperHeadZeroSixthHistory t L T d) :
    LowerFourthZeroSixthHistory t L T d := by
  have hT12 := old.1.1.2.2.1
  have hT17 := old.1.1.2.2.2.1
  obtain ⟨e,K,w,he,hKL,hK,hnext,hmap,hgrow,hw,hp,htail,hage⟩ := old.2
  have hw0 : w=0 := by
    by_cases hw1 : w=1
    · have hbad : wordPrefix (columnSum e K) 7=[15,9,12,14,10,9,T-10] := by
        simpa only [hw1,Nat.mul_one] using hp
      exact False.elim (actual_fifteen_nine_twelve_fourteen_small_seventh_impossible
        (t-1) K (T-10) e hK (by omega) (by omega) he hbad)
    · omega
  have hfinal : wordPrefix (columnSum e K) 7=[15,9,12,5,10,9,T-10] := by
    simpa only [hw0,Nat.mul_zero,Nat.add_zero] using hp
  have hp6 := congrArg (fun xs : List Nat => xs.take 6) hfinal
  change wordPrefix (columnSum e K) 6=[15,9,12,5+9*0,10,9] at hp6
  have hinner := actual_fifteen_nine_twelve_six_history
    (t-1) K 0 e hK (by decide) he hp6
  exact ⟨old,e,K,he,hKL,hK,hnext,hmap,hgrow,hfinal,htail,hinner,hage⟩

end Actual196FifteenNineTwelveUpperFourthObstruction

#print axioms Actual196FifteenNineTwelveUpperFourthObstruction.actual_fifteen_nine_twelve_fourteen_small_seventh_impossible
#print axioms Actual196FifteenNineTwelveUpperFourthObstruction.refine_zero_sixth_lower_fourth
