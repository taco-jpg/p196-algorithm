import Lean
import P196.Actual196FirstFamilyZeroSixthThirdRestriction

/-!
The remaining lower-head zero-sixth branch is excluded by one further SAME carry step.
All original actual predecessors and exact widths are retained.
-/
namespace Actual196FirstFamilyZeroSixthUpperHead

open Actual196SixThirteenFirstFamilyZeroSixth
open Actual196FirstFamilyZeroSixthThirdRestriction
open Actual196TwelveTwelveUpperFifthThirdOneAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveTwelveSixteenZeroSeventh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


private theorem twelve_after_two_source
    (u C v w : Nat) (hu : u<2) (hC : C<19) (hv : v<2) (hw : w<2)
    (hy : SevenColumn.carry C w=v)
    (he : 12=SevenColumn.lowDigit C u+SevenColumn.lowDigit (2+9*u) v) :
    u=0 ∧ C=9 ∧ v=1 ∧ w=1 ∧ SevenColumn.carry C u=0 := by
  have hu01 : u=0 ∨ u=1 := by omega
  have hv01 : v=0 ∨ v=1 := by omega
  have hw01 : w=0 ∨ w=1 := by omega
  rcases hu01 with rfl|rfl <;> rcases hv01 with rfl|rfl <;>
    rcases hw01 with rfl|rfl <;>
    simp_all [SevenColumn.carry,SevenColumn.lowDigit] <;> omega

private theorem seven_ten_five_twelve_fourteen_growing_impossible
    (s : List Nat) (h : OverflowTail [10,5,12,14] s 16 1 1)
    (hs : s.headD 0=12) : False := by
  obtain ⟨A,z,s1,hs0,_hA,_hz,_hy0,_he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 :=
    (congrArg (fun xs : List Nat => xs.headD 0) hs0).symm.trans hs
  obtain ⟨B,u,s2,_hs1,hB,hu,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hlowA : SevenColumn.carry A 1=1 := by
    rw [hA12]
    all_goals decide +kernel
  have hz1 : z=1 := by
    rw [hA12] at hy1
    unfold SevenColumn.carry at hy1
    omega
  rw [hA12,hz1] at hy1
  rw [hlowA,hA12] at he1
  rw [hlowA] at tail1
  obtain ⟨C,v,s3,_hs2,hC,hv,hy2,he2,tail2⟩ := overflow_uncons tail1
  have hform := growing_source_balance 3 2 1 B u v
    (by decide) (by decide) (by decide) hB hu hv hy1 he1 hy2
  rw [hform.2,hform.1] at he2
  rw [hform.2] at tail2
  obtain ⟨D,w,_s4,_hs3,_hD,hw,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have hc := twelve_after_two_source u C v w hu hC hv hw hy3 he2
  rw [hc.2.2.2.2,hc.2.1,hc.2.2.2.1] at he3
  change 14=SevenColumn.lowDigit D 0+0 at he3
  have hrem : SevenColumn.lowDigit D 0<10 := Nat.mod_lt _ (by decide)
  omega

private theorem fifteen_zero_twelve_five_ten_nongrowing_source
    (s : List Nat)
    (h : NoOverflow [15,0,12,5,10] s 0 0) :
    s=[7,10,5,12,14] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=7 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 15 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperThirdAccepted% nongrowing_zero_reverse_one) A1 z1 hA1 hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=5 ∧ z2=1 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 12 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=12 ∧ z3=1 ∧ SevenColumn.carry A3 0=1 := by
    simpa using nongrowing_inverse_unique 5 A3 0 1 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=14 :=
    (nongrowing_inverse_unique 10 A4 1 1 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4).1
  have hs5 : s5=[] := by cases tail4 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1,h4]

private theorem image_five_local
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hmap : ∀ j, j<L → nextColumns q K j=columnSum d L j) :
    wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d L) 5 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
    hmap 3 (by omega),hmap 4 (by omega)]

theorem actual_fifteen_zero_twelve_five_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,0,12,5,10]) : False := by
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have history := actual_fifteen_zero_two_predecessor_history t L d hL hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := history.2.2.2
  let q := columnSum u K
  have hqa : Admissible K q := canonical_admissible _ _ _ hu
  have hip := (image_five_local q K L d (by omega) hmapu).trans hp
  have hno := nongrowing_prefix q K 5 [15,0,12,5,10] hqa (by omega) hng hip
  have hpU := fifteen_zero_twelve_five_ten_nongrowing_source _ hno
  let z := columnSum e J
  have hza : Admissible J z := canonical_admissible _ _ _ he
  have hipG := (image_five_local z J K u (by omega) hmape).trans hpU
  have htail := actual_overflowTail z J 1 4 hza (by decide) hJ hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns z J) 1 4) (segment z 1 4)
    (z 0) (SevenColumn.carry (z 0) 0) 1 at htail
  have hhead : z 0=16 := congrArg (fun xs : List Nat => xs.getD 0 0) hep
  have hsecond : z 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have hrest := congrArg List.tail hipG
  change segment (nextColumns z J) 1 4=[10,5,12,14] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide
  rw [hrest,hhead,hlow] at htail
  have hsource : (segment z 1 4).headD 0=12 := hsecond
  exact seven_ten_five_twelve_fourteen_growing_impossible _ htail hsource

def UpperHeadZeroSixthHistory
    (t L T : Nat) (d : Nat → Nat) : Prop :=
  UpperThirdZeroSixthHistory t L T d ∧
  ∃ e K w,
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧ w<2 ∧
    wordPrefix (columnSum e K) 7=[15,9,12,5+9*w,10,9,T-10] ∧
    OverflowTail [6,3,8,6,0,T] (segment (columnSum e K) 1 6) 15 1 1 ∧
    t-1<t

theorem refine_zero_sixth_upper_head
    (t L T : Nat) (d : Nat → Nat)
    (old : UpperThirdZeroSixthHistory t L T d) :
    UpperHeadZeroSixthHistory t L T d := by
  obtain ⟨e,K,u,w,he,hKL,hK,hnext,hmap,hgrow,hu,hw,hsmall,hp,htail,hage⟩ := old.2
  have hu1 : u=1 := by
    by_cases hu0 : u=0
    · have hw0 := hsmall hu0
      have hp5 := congrArg (fun xs : List Nat => xs.take 5) hp
      have hbad : wordPrefix (columnSum e K) 5=[15,0,12,5,10] := by
        simpa only [hu0,hw0,Nat.mul_zero,Nat.add_zero] using hp5
      exact False.elim (actual_fifteen_zero_twelve_five_ten_impossible
        (t-1) K e (by omega) he hbad)
    · omega
  have hfinal : wordPrefix (columnSum e K) 7=[15,9,12,5+9*w,10,9,T-10] := by
    simpa only [hu1,Nat.mul_one] using hp
  exact ⟨old,e,K,w,he,hKL,hK,hnext,hmap,hgrow,hw,hfinal,htail,hage⟩

end Actual196FirstFamilyZeroSixthUpperHead

#print axioms Actual196FirstFamilyZeroSixthUpperHead.actual_fifteen_zero_twelve_five_ten_impossible
#print axioms Actual196FirstFamilyZeroSixthUpperHead.refine_zero_sixth_upper_head
