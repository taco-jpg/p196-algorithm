import Lean
import P196.Actual196FifteenNineTwelveIncoming

/-! A correlated sixth coefficient in the SAME two-step actual history.
The ninth-output alternatives remain until the genuine growing map
excludes the upper one in the lower fourth-bit case. -/
namespace Actual196FifteenNineTwelveSixIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FifteenNineTwelveIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_upper_six_source
    (w : Nat) (hw : w<2) (s : List Nat)
    (h : NoOverflow [15,9,12,5+9*w,10,9] s 0 0)
    (hs3 : s.take 3=[7,14,15]) :
    ∃ F, (F=9 ∨ F=14) ∧ (w=1 → F=14) ∧
      s=[7,14,15,12+4*w,4+10*w,F] := by
  obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=7 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 15 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,s2,hs1,_hB,hz1,_hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hB14 : B=14 := by
    rw [hs0,hs1] at hs3
    exact congrArg (fun xs : List Nat => xs.getD 1 0) hs3
  have hz11 : z1=1 := by
    rw [hB14] at he1
    simp only [SevenColumn.lowDigit] at he1
    omega
  have hBcarry : SevenColumn.carry B 0=1 := by
    rw [hB14]
    all_goals decide +kernel
  rw [hBcarry,hz11] at tail1
  obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=15 ∧ z2=1 ∧ SevenColumn.carry C 1=1 := by
    simpa using nongrowing_inverse_unique 12 C 1 1 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,s4,hs3',hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=12+4*w ∧ z3=w ∧ SevenColumn.carry D 1=1 := by
    have hw01 : w=0 ∨ w=1 := by omega
    rcases hw01 with rfl | rfl
    · simpa using nongrowing_inverse_unique 5 D 1 1 z3
        (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
    · simpa using nongrowing_inverse_unique 14 D 1 1 z3
        (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,s5,hs4,hE,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : E=4+10*w ∧ z4=1 ∧ SevenColumn.carry E 1=w := by
    have hw01 : w=0 ∨ w=1 := by omega
    rcases hw01 with rfl | rfl
    · simpa using nongrowing_inverse_unique 10 E 1 0 z4
        (by decide) (by decide) (by decide) hE (by decide) hz4 hy4 he4
    · simpa using nongrowing_inverse_unique 10 E 1 1 z4
        (by decide) (by decide) (by decide) hE (by decide) hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,z5,s6,hs5,hF,hz5,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hFcases : (F=9 ∨ F=14) ∧ (w=1 → F=14) := by
    have hw01 : w=0 ∨ w=1 := by omega
    rcases hw01 with rfl | rfl
    · have hf := (fifteenNineSplit% nine_zero_one_complete_sources)
        F z5 hF hz5 hy5 he5
      constructor
      · rcases hf with ⟨h9,_hz,_hlow⟩ | ⟨h14,_hz,_hlow⟩
        · exact Or.inl h9
        · exact Or.inr h14
      · intro hbad
        omega
    · have h14 : F=14 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy5 he5
        omega
      exact ⟨Or.inr h14,fun _ => h14⟩
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨F,hFcases.1,hFcases.2,?_⟩
  rw [hs0,hs1,hs2,hs3',hs4,hs5,hs6,h0.1,hB14,h2.1,h3.1,h4.1]

private theorem zero_after_four_source
    (c D z r : Nat) (hc : c<2) (hD : D<19) (hz : z<2) (hr : r<2)
    (hy : SevenColumn.carry (4+9*c) z=c)
    (he : 4=SevenColumn.lowDigit D c+SevenColumn.lowDigit (4+9*c) z)
    (hnext : SevenColumn.carry D r=z) :
    D=9*z ∧ SevenColumn.carry D c=z := by
  have hc01 : c=0 ∨ c=1 := by omega
  have hz01 : z=0 ∨ z=1 := by omega
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hc01 with rfl | rfl <;>
    rcases hz01 with rfl | rfl <;>
    rcases hr01 with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    constructor <;> omega

private theorem growing_lower_four_sixth_bound
    (F : Nat) (s : List Nat)
    (h : OverflowTail [14,15,12,4,F] s 16 1 1) : F≤10 := by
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
  obtain ⟨D,z,_s4,_hs3,hD,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 8 4 b C c z
    (by decide) (by decide) hb hC hc hz hy2 he2 hy3
  rw [h2.1] at hy3
  rw [h2.2,h2.1] at he3
  rw [h2.2] at tail3
  obtain ⟨E,r,_s5,_hs4,_hE,hr,hy4,he4,_tail4⟩ := overflow_uncons tail3
  have h3 := zero_after_four_source c D z r hc hD hz hr hy3 he3 hy4
  rw [h3.1] at hy4
  rw [h3.2,h3.1] at he4
  have hbound := growing_output_bounds 0 z F E r hz hr
    (by simpa only [Nat.zero_add] using hy4)
    (by simpa only [Nat.zero_add] using he4)
  omega

private theorem image_six
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
    hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]

def FifteenNineTwelveSixActualHistory
    (t L w : Nat) (d : Nat → Nat) : Prop :=
  FifteenNineTwelveActualHistory t L d ∧ 7≤L ∧ w<2 ∧
  wordPrefix (columnSum d L) 6=[15,9,12,5+9*w,10,9] ∧
  ∃ e K f J a b,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 7≤K ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ J+1=K ∧ 6≤J ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 6=[7,14,15,12+4*w,4+10*w,9+5*w] ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=1 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum f J) 3=[16,7+9*a,8+9*b] ∧
    t-1<t ∧ (t-1)-1<t-1

theorem actual_fifteen_nine_twelve_six_history
    (t L w : Nat) (d : Nat → Nat) (hL : 7≤L) (hw : w<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,9,12,5+9*w,10,9]) :
    FifteenNineTwelveSixActualHistory t L w d := by
  have hp3 := congrArg (fun xs : List Nat => xs.take 3) hp
  change wordPrefix (columnSum d L) 3=[15,9,12] at hp3
  have old := actual_fifteen_nine_twelve_two_step_history t L d (by omega) hd hp3
  obtain ⟨e,K,f,J,a,b,he,hKL,_hK5,hf,hJK,_hJ4,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,hfPrefix,heAge,hfAge⟩ :=
    old.2.2.2
  let q := columnSum e K
  have hqa : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_six q K L d (by omega) heMap).trans hp
  have hno := nongrowing_prefix q K 6 [15,9,12,5+9*w,10,9]
    hqa (by omega) heMode hip
  have hs3 : (wordPrefix q 6).take 3=[7,14,15] := by
    change wordPrefix q 3=[7,14,15]
    exact hePrefix
  obtain ⟨F,hFcases,hFone,hq6⟩ := nongrowing_upper_six_source w hw _ hno hs3
  let p := columnSum f J
  have hpa : Admissible J p := canonical_admissible _ _ _ hf
  have hipG := (image_six p J K e (by omega) hfMap).trans hq6
  have htail := actual_overflowTail p J 1 5 hpa (by decide) (by omega) hfMode
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hfMode] at htail
  change OverflowTail (segment (nextColumns p J) 1 5) (segment p 1 5)
    (p 0) (SevenColumn.carry (p 0) 0) 1 at htail
  have hhead : p 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) hfPrefix
  have hrest := congrArg List.tail hipG
  change segment (nextColumns p J) 1 5=[14,15,12+4*w,4+10*w,F] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide
  rw [hrest,hhead,hlow] at htail
  have hF : F=9+5*w := by
    by_cases hw0 : w=0
    · have htail0 : OverflowTail [14,15,12,4,F] (segment p 1 5) 16 1 1 := by
        simpa only [hw0,Nat.mul_zero,Nat.add_zero] using htail
      have hbound := growing_lower_four_sixth_bound F _ htail0
      omega
    · have hw1 : w=1 := by omega
      have hF14 := hFone hw1
      omega
  have hfinal : wordPrefix q 6=[7,14,15,12+4*w,4+10*w,9+5*w] := by
    simpa only [hF] using hq6
  exact ⟨old,hL,hw,hp,e,K,f,J,a,b,he,hKL,by omega,hf,hJK,by omega,
    heWidth,heMap,heMode,hfinal,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge⟩

end Actual196FifteenNineTwelveSixIncoming

#print axioms Actual196FifteenNineTwelveSixIncoming.actual_fifteen_nine_twelve_six_history
