import P196.CapActualFourTenSixteenSevenGrowingRestriction
import P196.Actual196SixThirteenFourSevenObstruction

/-!
Retain the SAME actual predecessors of the remaining [4,10,16,7] arm.
The growing predecessor [13,6,9,17] must itself have the SAME nongrowing
predecessor [6,13,9,8]. The alternative [6,13,4,8] is excluded by the
accepted actual [3,6,12,3] obstruction. The source-nine alternative remains
explicit until the actual four-eight obstruction removes the other arm.
The surviving [6,13,9,8] row and the full original branch remain open.
The accepted short-prefix extraction layouts receive zero independent credit.
No inverse computation, numerical orbit, native execution or global claim.
-/
namespace CapActualThirteenSixNineSeventeenRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196SixThirteenFourSevenObstruction
open CapActualFourTenSixteenSevenGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem six_thirteen_four_eight_growing_false
    (s : List Nat) (h : OverflowTail [13,4,8] s 15 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,q,_s2,_hs1,_hb,hq,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨haeq,halow⟩ := growing_source_balance 6 7 1 a p q
    (by decide) (by decide) (by decide) ha hp hq hy0 he0 hy1
  rw [halow,haeq] at he1
  rw [haeq] at hy1
  have hbound := growing_output_bounds 7 p 4 b q hp hq hy1 he1
  omega

private theorem six_thirteen_four_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,13,4,8] s 0 0) :
    ∃ rest, s = 3 :: 6 :: 12 :: 3 :: rest := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 6 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha03 : a0=3 := by simpa using hfirst
  have hz00 : z0=0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 13 a1 0 0 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha16 : a1=6 := by simpa using hsecond
  have hz11 : z1=1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hthird,hport2,hlow2⟩ :=
    nongrowing_inverse_unique 4 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 he2
  have ha212 : a2=12 := by simpa using hthird
  have hz20 : z2=0 := by simpa using hport2
  rw [hlow2,hz20] at tail2
  obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hfourth,_hport3,_hlow3⟩ :=
    nongrowing_inverse_unique 8 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
  have ha33 : a3=3 := by simpa using hfourth
  exact ⟨s4,by rw [hs0,hs1,hs2,hs3,ha03,ha16,ha212,ha33]⟩

theorem actual_six_thirteen_four_eight_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,13,4,8]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 6 [13,4,8] (by decide) (by decide)
      six_thirteen_four_eight_growing_false
      q K ha (by change 4≤K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 6 13 4 8 d hL hd hp hmode
  obtain ⟨_rest,hs⟩ := six_thirteen_four_eight_nongrowing_source _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change columnSum e K 0 = 3 at h0
  change columnSum e K 1 = 6 at h1
  change columnSum e K 2 = 12 at h2
  change columnSum e K 3 = 3 at h3
  have hprefix : wordPrefix (columnSum e K) 4 = [3,6,12,3] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact actual_three_six_twelve_three_impossible (t-1) K e (by omega) he hprefix

private theorem nine_lower_one_reverse_zero
    (a z : Nat) (hz : z<2)
    (hc : SevenColumn.carry a z=0)
    (he : 9=SevenColumn.lowDigit a 1+SevenColumn.lowDigit a z) :
    (a=4 ∧ z=0 ∧ SevenColumn.carry a 1=0) ∨
    (a=9 ∧ z=0 ∧ SevenColumn.carry a 1=1) := by
  have hsum : a+z<10 := by
    unfold SevenColumn.carry at hc
    omega
  by_cases ha9 : a=9
  · have hz0 : z=0 := by omega
    exact Or.inr ⟨ha9,hz0,by
      simp only [ha9,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv]⟩
  · have hsmall : a+1<10 := by omega
    have hm1 := Nat.mod_eq_of_lt hsmall
    have hmz := Nat.mod_eq_of_lt hsum
    simp only [SevenColumn.lowDigit,hm1,hmz] at he
    have ha4 : a=4 := by omega
    have hz0 : z=0 := by omega
    exact Or.inl ⟨ha4,hz0,by
      simp only [ha4,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv]⟩

private theorem thirteen_six_nine_seventeen_nongrowing_source
    (s : List Nat) (h : NoOverflow [13,6,9,17] s 0 0) :
    (∃ rest, s=6::13::4::8::rest) ∨
    (∃ rest, s=6::13::9::8::rest) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 13 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha06 : a0=6 := by simpa using hfirst
  have hz01 : z0=1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,hport1,hlow1⟩ :=
    nongrowing_inverse_unique 6 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha113 : a1=13 := by simpa using hsecond
  have hz10 : z1=0 := by simpa using hport1
  rw [hlow1,hz10] at tail1
  obtain ⟨a2,z2,_s3,hs2,_ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  rcases nine_lower_one_reverse_zero a2 z2 hz2 hy2 he2 with
    ⟨ha24,hz20,hlow2⟩ | ⟨ha29,hz20,hlow2⟩
  · rw [hlow2,hz20] at tail2
    obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hfourth,_hport3,_hlow3⟩ :=
      nongrowing_inverse_unique 17 a3 0 0 z3
        (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
    have ha38 : a3=8 := by simpa using hfourth
    exact Or.inl ⟨s4,by rw [hs0,hs1,hs2,hs3,ha06,ha113,ha24,ha38]⟩
  · rw [hlow2,hz20] at tail2
    obtain ⟨a3,z3,s4,hs3,ha3,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hfourth,_hport3,_hlow3⟩ :=
      nongrowing_inverse_unique 17 a3 1 0 z3
        (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 he3
    have ha38 : a3=8 := by simpa using hfourth
    exact Or.inr ⟨s4,by rw [hs0,hs1,hs2,hs3,ha06,ha113,ha29,ha38]⟩

theorem actual_thirteen_six_nine_seventeen_nongrowing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[13,6,9,17]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 4=[6,13,9,8] := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[13,6,9,17] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun s : List Nat => s.getD 0 0) hip
    change nextColumns q K 0=13 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 13 6 9 17 d hL hd hp hmode
  rcases thirteen_six_nine_seventeen_nongrowing_source _ hno with
    ⟨_rest,hs⟩ | ⟨_rest,hs⟩
  · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
    change columnSum e K 0=6 at h0
    change columnSum e K 1=13 at h1
    change columnSum e K 2=4 at h2
    change columnSum e K 3=8 at h3
    have hprefix : wordPrefix (columnSum e K) 4=[6,13,4,8] := by
      rw [prefix_four,h0,h1,h2,h3]
    exact False.elim (actual_six_thirteen_four_eight_impossible
      (t-1) K e (by omega) he hprefix)
  · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
    change columnSum e K 0=6 at h0
    change columnSum e K 1=13 at h1
    change columnSum e K 2=9 at h2
    change columnSum e K 3=8 at h3
    have hprefix : wordPrefix (columnSum e K) 4=[6,13,9,8] := by
      rw [prefix_four,h0,h1,h2,h3]
    exact ⟨e,K,he,by omega,hKL,hw,hcols,ho,hprefix⟩

theorem actual_four_ten_sixteen_seven_two_predecessors
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,10,16,7]) :
    ∃ e K f H,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,6,9,17] ∧
      Canonical (orbit 196 ((t-1)-1)) f H ∧ 5≤H ∧ H=K ∧
      nextWidth (columnSum f H) H=K ∧
      (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H=0 ∧
      wordPrefix (columnSum f H) 4=[6,13,9,8] := by
  obtain ⟨e,K,he,hK,hKL,hw,hcols,ho,hpE⟩ :=
    actual_four_ten_sixteen_seven_growing_predecessor t L d hL hd hp
  obtain ⟨f,H,hf,hH,hHK,hwF,hcolsF,hoF,hpF⟩ :=
    actual_thirteen_six_nine_seventeen_nongrowing_predecessor
      (t-1) K e hK he hpE
  exact ⟨e,K,f,H,he,hK,hKL,hw,hcols,ho,hpE,hf,hH,hHK,hwF,hcolsF,hoF,hpF⟩

end CapActualThirteenSixNineSeventeenRestriction

#print axioms CapActualThirteenSixNineSeventeenRestriction.actual_six_thirteen_four_eight_impossible
#print axioms CapActualThirteenSixNineSeventeenRestriction.actual_thirteen_six_nine_seventeen_nongrowing_predecessor
#print axioms CapActualThirteenSixNineSeventeenRestriction.actual_four_ten_sixteen_seven_two_predecessors
