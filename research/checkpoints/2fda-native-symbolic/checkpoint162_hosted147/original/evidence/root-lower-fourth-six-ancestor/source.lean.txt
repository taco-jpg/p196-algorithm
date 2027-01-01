import Lean
import P196.Actual196FifteenNineTwelveSixIncoming
import P196.Actual196FifteenNineTwelveUpperSecondAncestor
import P196.CapActualThreeSevenSixNineSeventeenObstruction

/-!
The SAME lower-fourth actual history determines the complete six-cell growing
ancestor and orders its next two bits. Existing scalar and map interfaces are
reused. All original canonical witnesses, widths, full maps and ages remain.
-/
namespace Actual196FifteenNineTwelveLowerFourthSixAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FifteenNineTwelveIncoming
open Actual196FifteenNineTwelveSixIncoming
open Actual196FifteenNineTwelveUpperSecondAncestor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "lowerFourthSixAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenNineTwelveSixIncoming
    (`Actual196FifteenNineTwelveSixIncoming ++ n.getId)))

macro "lowerFourthZeroCellAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualThreeSevenSixNineSeventeenObstruction
    (`CapActualThreeSevenSixNineSeventeenObstruction ++ n.getId)))

private theorem nine_after_zero_terminal_source
    (E u v r : Nat) (hE : E<19) (hu : u<2) (hv : v<2) (hr : r<2)
    (huv : u≤v) (hy : SevenColumn.carry E r=v)
    (he : 9=SevenColumn.lowDigit E u+SevenColumn.lowDigit (9*u) v) :
    E=9+9*v ∧ r≤v ∧ SevenColumn.carry E u=v := by
  by_cases hv0 : v=0
  · have hu0 : u=0 := by omega
    have hE9 : E=9 := by
      have hy0 := hy
      have he0 := he
      simp only [hv0,hu0,SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0
      omega
    have hr0 : r=0 := by
      have hy0 := hy
      simp only [hE9,hv0,SevenColumn.carry] at hy0
      omega
    refine ⟨by omega,by omega,?_⟩
    simp [hE9,hu0,hv0,SevenColumn.carry]
  · have hv1 : v=1 := by omega
    have hE18 : E=18 := by
      by_cases hu0 : u=0
      · have hy1 := hy
        have he1 := he
        simp only [hv1,hu0,SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1
        omega
      · have hu1 : u=1 := by omega
        have hy1 := hy
        have he1 := he
        simp only [hv1,hu1,SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1
        omega
    refine ⟨by omega,by omega,?_⟩
    simp only [hE18,hv1,SevenColumn.carry]
    omega

private theorem lower_fourth_growing_six_source
    (s : List Nat)
    (h : OverflowTail [14,15,12,4,9] s 16 1 1) :
    ∃ a b c u v r, a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧ v<2 ∧ r<2 ∧
      u≤c ∧ u≤v ∧ r≤v ∧
      s=[7+9*a,8+9*b,4+9*c,9*u,9+9*v] ∧
      SevenColumn.carry (9+9*v) r=v := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,he1,tail1⟩ := overflow_uncons tail0
  have h0 := growing_source_balance 7 7 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 he0 hy1
  rw [h0.1] at hy1
  rw [h0.2,h0.1] at he1
  rw [h0.2] at tail1
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,he2,tail2⟩ := overflow_uncons tail1
  have h1 := growing_source_balance 7 8 a B b c
    (by decide) (by decide) ha hB hb hc hy1 he1 hy2
  rw [h1.1] at hy2
  rw [h1.2,h1.1] at he2
  rw [h1.2] at tail2
  obtain ⟨D,u,_s4,hs3,hD,hu,hy3,he3,tail3⟩ := overflow_uncons tail2
  have h2 := growing_source_balance 8 4 b C c u
    (by decide) (by decide) hb hC hc hu hy2 he2 hy3
  rw [h2.1] at hy3
  rw [h2.2,h2.1] at he3
  rw [h2.2] at tail3
  obtain ⟨E,v,s5,hs4,hE,hv,hy4,he4,tail4⟩ := overflow_uncons tail3
  have h3 := (lowerFourthSixAccepted% zero_after_four_source)
    c D u v hc hD hu hv hy3 he3 hy4
  have huc : u≤c := by
    have hlower := h3.2
    rw [h3.1] at hlower
    simp only [SevenColumn.carry] at hlower
    omega
  have huv : u≤v := by
    have hreverse := hy4
    rw [h3.1] at hreverse
    simp only [SevenColumn.carry] at hreverse
    omega
  rw [h3.2] at tail4
  obtain ⟨r,hr,hy5⟩ := tail4.outer_carry
  have heE : 9=SevenColumn.lowDigit E u+SevenColumn.lowDigit (9*u) v := by
    have he' := he4
    rw [h3.2,h3.1] at he'
    exact he'
  obtain ⟨hEshape,hrv,_hElower⟩ :=
    nine_after_zero_terminal_source E u v r hE hu hv hr huv hy5 heE
  have hs5 : s5=[] := by cases tail4 <;> rfl
  have hsource : s=[7+9*a,8+9*b,4+9*c,9*u,9+9*v] := by
    rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1,hEshape]
  have hterminal : SevenColumn.carry (9+9*v) r=v := by
    simpa only [hEshape] using hy5
  exact ⟨a,b,c,u,v,r,ha,hb,hc,hu,hv,hr,huc,huv,hrv,hsource,hterminal⟩

private theorem nongrowing_sixteen_sixteen_seventeen_four_zero_false
    (s : List Nat) (h : NoOverflow [16,16,17,4,0] s 0 0) : False := by
  obtain ⟨A,z0,_s1,_hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,_hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=8 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 16 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,_hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=8 ∧ z2=1 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 17 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,_s4,_hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=12 ∧ z3=0 ∧ SevenColumn.carry D 0=1 := by
    simpa using nongrowing_inverse_unique 4 D 0 1 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,z4,_s5,_hs4,_hE,hz4,hy4,he4,_tail4⟩ := nongrowing_uncons tail3
  have hzero := (lowerFourthZeroCellAccepted% zero_output_cell)
    E 1 0 z4 (by decide) hz4 hy4 he4
  omega

theorem actual_sixteen_sixteen_seventeen_four_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[16,16,17,4,0]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : L≤K+1 := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    split at hw <;> omega
  have hip6 := (lowerFourthSixAccepted% image_six) q K L d hL hcols
  have hip5 := congrArg (fun xs : List Nat => xs.take 5) hip6
  change wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 at hip5
  have hip := hip5.trans hp
  have hhead : nextColumns q K 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have ho : DecimalDigits.carry q K=0 :=
    forward_head_gt_ten_nongrowing q K ha (by omega)
  have hno := nongrowing_prefix q K 5 [16,16,17,4,0] ha (by omega) ho hip
  exact nongrowing_sixteen_sixteen_seventeen_four_zero_false _ hno

def LowerFourthSixAncestorHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  FifteenNineTwelveSixActualHistory t L 0 d ∧
  ∃ e K f J a b c u v r,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 7≤K ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ J+1=K ∧ 6≤J ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 6=[7,14,15,12,4,9] ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=1 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum f J) 3=[16,7+9*a,8+9*b] ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ a=1 ∧
    c<2 ∧ u<2 ∧ v<2 ∧ r<2 ∧ b≤c ∧ u≤c ∧ u≤v ∧ r≤v ∧
    wordPrefix (columnSum f J) 6=[16,16,8+9*b,4+9*c,9*u,9+9*v] ∧
    SevenColumn.carry (9+9*v) r=v

theorem refine_lower_fourth_six_ancestor
    (t L : Nat) (d : Nat → Nat)
    (old : FifteenNineTwelveSixActualHistory t L 0 d) :
    LowerFourthSixAncestorHistory t L d := by
  obtain ⟨e,K,f,J,a,b,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hePrefix,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge⟩ := old.2.2.2.2
  have hqe : wordPrefix (columnSum e K) 6=[7,14,15,12,4,9] := by
    simpa only [Nat.mul_zero,Nat.add_zero] using hePrefix
  let p := columnSum f J
  have hpa : Admissible J p := canonical_admissible _ _ _ hf
  have hip := ((lowerFourthSixAccepted% image_six) p J K e (by omega) hfMap).trans hqe
  have htail := actual_overflowTail p J 1 5 hpa (by decide) (by omega) hfMode
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hfMode] at htail
  change OverflowTail (segment (nextColumns p J) 1 5) (segment p 1 5)
    (p 0) (SevenColumn.carry (p 0) 0) 1 at htail
  have hhead : p 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) hfPrefix
  have hrest := congrArg List.tail hip
  change segment (nextColumns p J) 1 5=[14,15,12,4,9] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide
  rw [hrest,hhead,hlow] at htail
  obtain ⟨a',b',c,u,v,r,_ha',_hb',hc,hu,hv,hr,huc,huv,hrv,hsource,hterminal⟩ :=
    lower_fourth_growing_six_source _ htail
  have hq1 : p 1=7+9*a' :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hsource
  have hq2 : p 2=8+9*b' :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hsource
  have hq3 : p 3=4+9*c :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hsource
  have hq4 : p 4=9*u :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hsource
  have hq5 : p 5=9+9*v :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hsource
  have hold1 : p 1=7+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hfPrefix
  have hold2 : p 2=8+9*b :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hfPrefix
  have haa : a'=a := by omega
  have hbb : b'=b := by omega
  have ha1 := actual_sixteen_seven_eight_upper_second_bit
    ((t-1)-1) J a b f (by omega) ha hb hf hfPrefix
  have hp6 : wordPrefix p 6=[16,16,8+9*b,4+9*c,9*u,9+9*v] := by
    change [p 0,p 1,p 2,p 3,p 4,p 5]=[16,16,8+9*b,4+9*c,9*u,9+9*v]
    rw [hhead,hq1,hq2,hq3,hq4,hq5,haa,hbb,ha1]
  have hbc : b≤c := by
    by_cases hb0 : b=0
    · omega
    · have hb1 : b=1 := by omega
      by_cases hc1 : c=1
      · omega
      · have hc0 : c=0 := by omega
        have hu0 : u=0 := by omega
        have hfive := congrArg (fun xs : List Nat => xs.take 5) hp6
        change wordPrefix p 5=[16,16,8+9*b,4+9*c,9*u] at hfive
        have hbad : wordPrefix (columnSum f J) 5=[16,16,17,4,0] := by
          simpa only [hb1,hc0,hu0,Nat.mul_one,Nat.mul_zero,
            Nat.add_zero,Nat.reduceAdd] using hfive
        exact False.elim (actual_sixteen_sixteen_seventeen_four_zero_impossible
          ((t-1)-1) J f hJ6 hf hbad)
  exact ⟨old,e,K,f,J,a,b,c,u,v,r,he,hKL,hK7,hf,hJK,hJ6,
    heWidth,heMap,heMode,hqe,hfWidth,hfMap,hfMode,ha,hb,
    hfPrefix,heAge,hfAge,ha1,hc,hu,hv,hr,hbc,huc,huv,hrv,hp6,hterminal⟩

theorem actual_lower_fourth_six_ancestor
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,9,12,5,10,9]) :
    LowerFourthSixAncestorHistory t L d := by
  have old := actual_fifteen_nine_twelve_six_history t L 0 d hL (by decide) hd
    (by simpa only [Nat.mul_zero,Nat.add_zero] using hp)
  exact refine_lower_fourth_six_ancestor t L d old

end Actual196FifteenNineTwelveLowerFourthSixAncestor

#print axioms Actual196FifteenNineTwelveLowerFourthSixAncestor.actual_sixteen_sixteen_seventeen_four_zero_impossible
#print axioms Actual196FifteenNineTwelveLowerFourthSixAncestor.refine_lower_fourth_six_ancestor
#print axioms Actual196FifteenNineTwelveLowerFourthSixAncestor.actual_lower_fourth_six_ancestor
