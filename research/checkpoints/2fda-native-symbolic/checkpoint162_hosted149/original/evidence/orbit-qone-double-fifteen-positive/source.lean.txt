import Lean
import P196.Actual196FifteenZeroSixteenSixNineObstruction
import P196.Actual196CommonSourceHeadEighteenGrowingFrame

/-! The fifth-fifteen q1 arm retains both actual predecessors and the next reverse ports. Accepted zero/three/small/top-source-nine balances are invoked without reproving them. -/
namespace Actual196FifteenZeroSevenFifteenFifteenPositiveObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveUpperFifthThirdOneAncestry
open Actual196FifteenZeroSixteenSixNineObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "qoneDoubleFifteenHead%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196CommonSourceHeadEighteenGrowingFrame
    (`Actual196CommonSourceHeadEighteenGrowingFrame ++ n.getId)))

private theorem image_six
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 6≤L)
    (hmap : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
    nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]
  rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
    hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]

private theorem fifteen_zero_seven_fifteen_fifteen_nongrowing_source
    (B : Nat) (s : List Nat)
    (h : NoOverflow [15,0,7,15,15,B] s 0 0) :
    ∃ F z, F<19 ∧ z<2 ∧ SevenColumn.carry F z=1 ∧
      B=SevenColumn.lowDigit F 1+SevenColumn.lowDigit F z ∧
      s=[7,10,3,7,17,F] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=7 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 15 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (kOneMainAccepted% nongrowing_zero_reverse_one) A1 z1 hA1 hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=3 ∧ z2=0 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 7 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=7 ∧ z3=1 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 15 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=17 ∧ z4=1 ∧ SevenColumn.carry A4 0=1 := by
    simpa using nongrowing_inverse_unique 15 A4 0 1 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,z,s6,hs5,hF,hz,hyF,heF,tail5⟩ := nongrowing_uncons tail4
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨F,z,hF,hz,hyF,heF,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,h0.1,h1.1,h2.1,h3.1,h4.1]
  all_goals rfl

private theorem seven_ten_three_seven_seventeen_growing_sixth_bound
    (F : Nat) (s : List Nat)
    (h : OverflowTail [10,3,7,17,F] s 16 1 1)
    (hs : s.headD 0=12) : F≤9 := by
  obtain ⟨A,_u,s1,hs0,_hA,_hu,_hy0,_he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 :=
    (congrArg (fun xs : List Nat => xs.headD 0) hs0).symm.trans hs
  have hlA : SevenColumn.carry A 1=1 := by
    rw [hA12]
    all_goals decide +kernel
  rw [hlA,hA12] at tail0
  obtain ⟨B,p,s2,_hs1,hB,hp,_hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,s3,_hs2,hC,hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,s4,_hs3,hD,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨E,w,_s5,_hs4,_hE,hw,hy4,he4,_tail4⟩ := overflow_uncons tail3
  obtain ⟨hBvalue,hBlow,horder⟩ :=
    (kOneMainAccepted% three_after_twelve_source) B p r hB hp hr hy2 he1
  rw [hBlow] at he2 he3 he4
  rw [hBvalue] at he2
  obtain ⟨hCvalue,hClow⟩ :=
    (kOneMainAccepted% small_after_zero_nine_source) 7 C p r z
      (by decide) (by decide) hC hp hr hz horder hy3 he2
  rw [hClow,hCvalue] at he3
  rw [hClow] at he4
  obtain ⟨_hr0,_hz1,hD9,hw1,hDlow⟩ :=
    (qoneDoubleFifteenHead% growing_top_source_nine) 7 r D z w
      (by decide) (by decide) hr hD hz hw he3 hy4
  rw [hDlow,hD9,hw1] at he4
  change F=SevenColumn.lowDigit E 0 at he4
  have hrem : SevenColumn.lowDigit E 0<10 := by
    exact Nat.mod_lt _ (by decide)
  omega

theorem actual_fifteen_zero_seven_fifteen_fifteen_positive_impossible
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L) (hB : 1≤B)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,15,B]) : False := by
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have old := actual_fifteen_zero_two_predecessor_history t L d (by omega) hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,_hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := old.2.2.2
  let q := columnSum u K
  let v := columnSum e J
  have hq : Admissible K q := canonical_admissible _ _ _ hu
  have hv : Admissible J v := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K=0 at hng
  change DecimalDigits.carry v J=1 at hgrow
  have hip := (image_six q K L d (by omega) hmapu).trans hp
  have hno := nongrowing_prefix q K 6 [15,0,7,15,15,B] hq (by omega) hng hip
  obtain ⟨F,z,_hF,hz,hyF,heF,hsource⟩ :=
    fifteen_zero_seven_fifteen_fifteen_nongrowing_source B _ hno
  have hnext := (image_six v J K u (by omega) hmape).trans hsource
  have hhead : v 0=16 := congrArg (fun xs : List Nat => xs.headD 0) hep
  have hsecond : v 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have htail := actual_overflowTail v J 1 5 hv (by decide) (by omega) hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns v J) 1 5) (segment v 1 5)
    (v 0) (SevenColumn.carry (v 0) 0) 1 at htail
  have hrest := congrArg List.tail hnext
  change segment (nextColumns v J) 1 5=[10,3,7,17,F] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide +kernel
  rw [hrest,hhead,hlow] at htail
  have hF9 := seven_ten_three_seven_seventeen_growing_sixth_bound F _ htail hsecond
  have hFz : F=9 ∧ z=1 := by
    unfold SevenColumn.carry at hyF
    constructor <;> omega
  have hB0 : B=0 := by
    rw [hFz.1,hFz.2] at heF
    exact heF
  omega

end Actual196FifteenZeroSevenFifteenFifteenPositiveObstruction

#print axioms Actual196FifteenZeroSevenFifteenFifteenPositiveObstruction.actual_fifteen_zero_seven_fifteen_fifteen_positive_impossible
