import Lean
import P196.Actual196FifteenZeroSixteenSixNineObstruction

/-! Two sixth-column bounds on the retained q1 rows. The accepted actual
two-predecessor theorem and generic carry balances are reused on the same maps. -/
namespace Actual196FifteenZeroSevenMixedSixthBounds

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TwelveTwelveUpperFifthThirdOneAncestry
open Actual196FifteenZeroSixteenSixNineObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

private theorem fifteen_zero_seven_nongrowing_tail
    (A B C : Nat) (s : List Nat)
    (h : NoOverflow [15,0,7,A,B,C] s 0 0) :
    ∃ s3, s=[7,10,3]++s3 ∧ NoOverflow [A,B,C] s3 0 0 := by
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
  refine ⟨s3,?_,tail2⟩
  rw [hs0,hs1,hs2,h0.1,h1.1,h2.1]
  all_goals rfl

private theorem six_fifteen_nongrowing_source
    (B : Nat) (s : List Nat)
    (h : NoOverflow [15,0,7,6,15,B] s 0 0) :
    ∃ F z, F<19 ∧ z<2 ∧ SevenColumn.carry F z=1 ∧
      B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F z ∧
      s=[7,10,3,3,7,F] := by
  obtain ⟨s3,hs,tail2⟩ := fifteen_zero_seven_nongrowing_tail 6 15 B s h
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=3 ∧ z3=0 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 6 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=7 ∧ z4=1 ∧ SevenColumn.carry A4 0=0 := by
    simpa using nongrowing_inverse_unique 15 A4 0 0 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,z,s6,hs5,hF,hz,hyF,heF,tail5⟩ := nongrowing_uncons tail4
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨F,z,hF,hz,hyF,heF,?_⟩
  rw [hs,hs3,hs4,hs5,hs6,h3.1,h4.1]
  all_goals rfl

private theorem fifteen_six_nongrowing_source
    (B : Nat) (s : List Nat)
    (h : NoOverflow [15,0,7,15,6,B] s 0 0) :
    ∃ F z, F<19 ∧ z<2 ∧ SevenColumn.carry F z=0 ∧
      B=SevenColumn.lowDigit F 1+SevenColumn.lowDigit F z ∧
      s=[7,10,3,7,13,F] := by
  obtain ⟨s3,hs,tail2⟩ := fifteen_zero_seven_nongrowing_tail 15 6 B s h
  obtain ⟨A3,z3,s4,hs3,hA3,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : A3=7 ∧ z3=1 ∧ SevenColumn.carry A3 0=0 := by
    simpa using nongrowing_inverse_unique 15 A3 0 0 z3
      (by decide) (by decide) (by decide) hA3 (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨A4,z4,s5,hs4,hA4,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : A4=13 ∧ z4=0 ∧ SevenColumn.carry A4 0=1 := by
    simpa using nongrowing_inverse_unique 6 A4 0 1 z4
      (by decide) (by decide) (by decide) hA4 (by decide) hz4 hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,z,s6,hs5,hF,hz,hyF,heF,tail5⟩ := nongrowing_uncons tail4
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨F,z,hF,hz,hyF,heF,?_⟩
  rw [hs,hs3,hs4,hs5,hs6,h3.1,h4.1]
  all_goals rfl

private theorem growing_sixth_bounds_after_three
    (m n F : Nat) (s : List Nat)
    (hm : 1≤m) (hm8 : m≤8) (hn : 1≤n) (hn8 : n≤8)
    (h : OverflowTail [10,3,m,m+n,F] s 16 1 1)
    (hs : s.headD 0=12) : n≤F+1 ∧ F≤n+10 := by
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
    (kOneMainAccepted% small_after_zero_nine_source) m C p r z
      hm hm8 hC hp hr hz horder hy3 he2
  rw [hClow,hCvalue] at he3
  rw [hCvalue] at hy3
  rw [hClow] at he4
  obtain ⟨hDvalue,hDlow⟩ :=
    growing_source_balance m n r D z w hn hn8 hr hD hz hw hy3 he3 hy4
  rw [hDlow,hDvalue] at he4
  rw [hDvalue] at hy4
  exact growing_output_bounds n z F E w hz hw hy4 he4

private theorem growing_sixth_bound_from_same_map
    (K J m n F : Nat) (u e : Nat → Nat)
    (hK : 6≤K) (hJ : 6≤J)
    (hm : 1≤m) (hm8 : m≤8) (hn : 1≤n) (hn8 : n≤8)
    (hv : Admissible J (columnSum e J))
    (hmap : ∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i)
    (hp : wordPrefix (columnSum u K) 6=[7,10,3,m,m+n,F])
    (hep : wordPrefix (columnSum e J) 2=[16,12])
    (hgrow : DecimalDigits.carry (columnSum e J) J=1) :
    n≤F+1 ∧ F≤n+10 := by
  let v := columnSum e J
  change Admissible J v at hv
  change DecimalDigits.carry v J=1 at hgrow
  have hnext := (image_six v J K u hK hmap).trans hp
  have hhead : v 0=16 := congrArg (fun xs : List Nat => xs.headD 0) hep
  have hsecond : v 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep
  have htail := actual_overflowTail v J 1 5 hv (by decide) (by omega) hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns v J) 1 5) (segment v 1 5)
    (v 0) (SevenColumn.carry (v 0) 0) 1 at htail
  have hrest := congrArg List.tail hnext
  change segment (nextColumns v J) 1 5=[10,3,m,m+n,F] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide +kernel
  rw [hrest,hhead,hlow] at htail
  exact growing_sixth_bounds_after_three m n F _ hm hm8 hn hn8 htail hsecond

theorem actual_fifteen_zero_seven_six_fifteen_sixth_bound
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,6,15,B]) : B≤9 := by
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have old := actual_fifteen_zero_two_predecessor_history t L d (by omega) hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,_hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := old.2.2.2
  let q := columnSum u K
  have hq : Admissible K q := canonical_admissible _ _ _ hu
  have hv : Admissible J (columnSum e J) := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K=0 at hng
  have hip := (image_six q K L d (by omega) hmapu).trans hp
  have hno := nongrowing_prefix q K 6 [15,0,7,6,15,B] hq (by omega) hng hip
  obtain ⟨F,z,_hF,hz,hyF,heF,hsource⟩ := six_fifteen_nongrowing_source B _ hno
  have hbound := growing_sixth_bound_from_same_map K J 3 4 F u e
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    hv hmape hsource hep hgrow
  have hF14 : F≤14 := hbound.2
  by_cases hsmall : F≤9
  · have hFz : F=9 ∧ z=1 := by
      unfold SevenColumn.carry at hyF
      constructor <;> omega
    rw [hFz.1,hFz.2] at heF
    change B=9 at heF
    omega
  · have hc0 : SevenColumn.carry F 0=1 := by
      unfold SevenColumn.carry
      omega
    have hsum0 := (kOneMainAccepted% low_carry_sum) F 0
    have hsumz := (kOneMainAccepted% low_carry_sum) F z
    rw [hc0] at hsum0
    rw [hyF] at hsumz
    omega

theorem actual_fifteen_zero_seven_fifteen_six_sixth_bound
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,6,B]) : 9≤B := by
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have old := actual_fifteen_zero_two_predecessor_history t L d (by omega) hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,_hJ,_hnextu,_hnexte,hmapu,hmape,
    hng,hgrow,_hup,hep,_hageu,_hagee⟩ := old.2.2.2
  let q := columnSum u K
  have hq : Admissible K q := canonical_admissible _ _ _ hu
  have hv : Admissible J (columnSum e J) := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K=0 at hng
  have hip := (image_six q K L d (by omega) hmapu).trans hp
  have hno := nongrowing_prefix q K 6 [15,0,7,15,6,B] hq (by omega) hng hip
  obtain ⟨F,z,_hF,hz,hyF,heF,hsource⟩ := fifteen_six_nongrowing_source B _ hno
  have hbound := growing_sixth_bound_from_same_map K J 7 6 F u e
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    hv hmape hsource hep hgrow
  have hF5 : 5≤F := by omega
  have hF9 : F≤9 := by
    unfold SevenColumn.carry at hyF
    omega
  by_cases hlast : F=9
  · have hz0 : z=0 := by
      rw [hlast] at hyF
      unfold SevenColumn.carry at hyF
      omega
    rw [hlast,hz0] at heF
    change B=9 at heF
    omega
  · have hc1 : SevenColumn.carry F 1=0 := by
      unfold SevenColumn.carry
      omega
    have hsum1 := (kOneMainAccepted% low_carry_sum) F 1
    have hsumz := (kOneMainAccepted% low_carry_sum) F z
    rw [hc1] at hsum1
    rw [hyF] at hsumz
    omega

end Actual196FifteenZeroSevenMixedSixthBounds

#print axioms Actual196FifteenZeroSevenMixedSixthBounds.actual_fifteen_zero_seven_six_fifteen_sixth_bound
#print axioms Actual196FifteenZeroSevenMixedSixthBounds.actual_fifteen_zero_seven_fifteen_six_sixth_bound
