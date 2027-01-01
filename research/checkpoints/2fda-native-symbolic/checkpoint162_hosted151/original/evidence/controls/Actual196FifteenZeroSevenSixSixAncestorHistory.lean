import Lean
import P196.Actual196FifteenZeroSevenMixedSixthBounds
import P196.Actual196SixteenTwelveZeroThreeObstruction

/-!
SAME actual refinement of the [15,0,7,6,6,B] arm.
The old [15,0] witnesses and full maps are retained. A five-column
nongrowing obstruction removes only the p=1,r=0 source subcase.
All unselected original arms remain open.
-/
namespace Actual196FifteenZeroSevenSixSixAncestorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TwelveTwelveUpperFifthThirdOneAncestry
open Actual196FifteenZeroSixteenSixNineObstruction
open Actual196SixteenTwelveZeroThreeObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "mixedSixSixPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenZeroSevenMixedSixthBounds
    (`Actual196FifteenZeroSevenMixedSixthBounds ++ n.getId)))

private theorem sixteen_twelve_nine_twelve_zero_nongrowing_false
    (s : List Nat) (h : NoOverflow [16,12,9,12,0] s 0 0) : False := by
  obtain ⟨A,a,s1,_hs0,hA,ha,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ a=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 a
      (by decide) (by decide) (by decide) hA (by decide) ha hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,b,s2,_hs1,hB,hb,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=6 ∧ b=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 12 B 0 0 b
      (by decide) (by decide) (by decide) hB (by decide) hb hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,c,s3,_hs2,_hC,hc,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := (kOneMainPrior% nongrowing_nine_zero_zero_source) C c hc hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,d,s4,_hs3,hD,hd,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=16 ∧ d=0 ∧ SevenColumn.carry D 0=1 := by
    simpa using nongrowing_inverse_unique 12 D 0 1 d
      (by decide) (by decide) (by decide) hD (by decide) hd hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨E,n,_s5,_hs4,_hE,_hn,hy4,he4,_tail4⟩ := nongrowing_uncons tail3
  exact (kOneMainAccepted% nongrowing_zero_lower_one_impossible) E n hy4 he4

theorem actual_sixteen_twelve_nine_twelve_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[16,12,9,12,0]) : False := by
  have hp4 : wordPrefix (columnSum d L) 4=[16,12,9,12] :=
    congrArg (fun xs : List Nat => xs.take 4) hp
  obtain ⟨e,K,he,hKL,_hnext,hmap,hmode,_hno4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.actual_nongrowing_four_relation
      t L 16 12 9 12 d (by omega) hd hp4 (by
        intro q K ha _hK hip
        have hhead : nextColumns q K 0=16 :=
          congrArg (fun xs : List Nat => xs.headD 0) hip
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  let a := columnSum e K
  have ha : Admissible K a := canonical_admissible _ _ _ he
  have h0 := hmap 0 (by omega)
  have h1 := hmap 1 (by omega)
  have h2 := hmap 2 (by omega)
  have h3 := hmap 3 (by omega)
  have h4 := hmap 4 (by omega)
  have hip : wordPrefix (nextColumns a K) 5=[16,12,9,12,0] := by
    change [nextColumns a K 0,nextColumns a K 1,nextColumns a K 2,
      nextColumns a K 3,nextColumns a K 4]=[16,12,9,12,0]
    rw [h0,h1,h2,h3,h4]
    exact hp
  have hno := nongrowing_prefix a K 5 [16,12,9,12,0] ha (by omega) hmode hip
  exact sixteen_twelve_nine_twelve_zero_nongrowing_false _ hno

private theorem six_six_nongrowing_source
    (B : Nat) (s : List Nat) (h : NoOverflow [15,0,7,6,6,B] s 0 0) :
    ∃ F a, F<19 ∧ a<2 ∧ SevenColumn.carry F a=0 ∧
      B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F a ∧
      s=[7,10,3,3,3,F] := by
  obtain ⟨s3,hs,tail⟩ := (mixedSixSixPrior% fifteen_zero_seven_nongrowing_tail) 6 6 B s h
  obtain ⟨C,c,s4,hs3,hC,hc,hy3,he3,tail3⟩ := nongrowing_uncons tail
  have h3 : C=3 ∧ c=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 6 C 0 0 c
      (by decide) (by decide) (by decide) hC (by decide) hc hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨D,d,s5,hs4,hD,hd,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have h4 : D=3 ∧ d=0 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 6 D 0 0 d
      (by decide) (by decide) (by decide) hD (by decide) hd hy4 he4
  rw [h4.2.2,h4.2.1] at tail4
  obtain ⟨F,a,s6,hs5,hF,ha,hy5,he5,tail5⟩ := nongrowing_uncons tail4
  have hs6 : s6=[] := by cases tail5 <;> rfl
  refine ⟨F,a,hF,ha,hy5,he5,?_⟩
  rw [hs,hs3,hs4,hs5,hs6,h3.1,h4.1]
  all_goals rfl

private theorem zero_increment_after_three_source
    (D q r z : Nat) (hD : D<19) (hq : q<2) (hr : r<2) (hz : z<2)
    (he : 3=SevenColumn.lowDigit D q+SevenColumn.lowDigit (3+9*q) r)
    (hy : SevenColumn.carry D z=r) :
    D=9*r ∧ SevenColumn.carry D q=r ∧ r≤q := by
  have hqcases : q=0 ∨ q=1 := by omega
  have hrcases : r=0 ∨ r=1 := by omega
  rcases hqcases with rfl | rfl
  · rcases hrcases with rfl | rfl
    · have hlow : SevenColumn.lowDigit D 0=0 := by
        change 3=SevenColumn.lowDigit D 0+3 at he
        omega
      have h := (kOneMainReturn% low_zero_zero_reverse_zero) D z hD hz hy hlow
      exact ⟨h.1,h.2,by decide⟩
    · change 3=SevenColumn.lowDigit D 0+4 at he
      omega
  · rcases hrcases with rfl | rfl
    · have hlow : SevenColumn.lowDigit D 1=1 := by
        change 3=SevenColumn.lowDigit D 1+2 at he
        omega
      have h := (kOneMainReturn% low_one_one_reverse_zero) D z hD hz hy hlow
      exact ⟨h.1,h.2,by decide⟩
    · have hlow : SevenColumn.lowDigit D 1=0 := by
        change 3=SevenColumn.lowDigit D 1+3 at he
        omega
      have hD9 : D=9 := by
        unfold SevenColumn.lowDigit at hlow
        omega
      refine ⟨hD9,?_,by decide⟩
      rw [hD9]
      all_goals decide +kernel

private theorem growing_six_six_source
    (F : Nat) (hF2 : 2≤F) (hF8 : F≤8) (s : List Nat)
    (h : OverflowTail [10,3,3,3,F] s 16 1 1)
    (hs : s.headD 0=12) :
    ∃ p q r z n,
      p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧ n<2 ∧ p≤q ∧ r≤q ∧ r≤z ∧
      s=[12,9*p,3+9*q,9*r,F+9*z] ∧
      SevenColumn.carry (3+9*q) r=q ∧
      SevenColumn.carry (9*r) z=r ∧
      SevenColumn.carry (F+9*z) n=z ∧
      SevenColumn.carry (F+9*z) r=z ∧
      F=SevenColumn.lowDigit (F+9*z) r+SevenColumn.lowDigit (9*r) z := by
  obtain ⟨A,_u,s1,hs0,_hA,_hu,_hy0,_he0,tail0⟩ := overflow_uncons h
  have hA12 : A=12 :=
    (congrArg (fun xs : List Nat => xs.headD 0) hs0).symm.trans hs
  have hlA : SevenColumn.carry A 1=1 := by
    rw [hA12]
    all_goals decide +kernel
  rw [hlA,hA12] at tail0
  obtain ⟨B,p,s2,hs1,hB,hp,_hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,q,s3,hs2,hC,hq,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,r,s4,hs3,hD,hr,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨E,z,s5,hs4,hE,hz,hy4,he4,tail4⟩ := overflow_uncons tail3
  obtain ⟨n,hn,hy5⟩ := tail4.outer_carry
  obtain ⟨hBvalue,hBlow,hpq⟩ :=
    (kOneMainAccepted% three_after_twelve_source) B p q hB hp hq hy2 he1
  rw [hBlow] at he2 he3 he4
  rw [hBvalue] at he2
  obtain ⟨hCvalue,hClow⟩ :=
    (kOneMainAccepted% small_after_zero_nine_source) 3 C p q r
      (by decide) (by decide) hC hp hq hr hpq hy3 he2
  rw [hClow,hCvalue] at he3
  rw [hCvalue] at hy3
  rw [hClow] at he4
  obtain ⟨hDvalue,hDlow,hrq⟩ :=
    zero_increment_after_three_source D q r z hD hq hr hz he3 hy4
  rw [hDlow,hDvalue] at he4
  rw [hDvalue] at hy4
  have hrz : r≤z := by
    unfold SevenColumn.carry at hy4
    omega
  have hyD : SevenColumn.carry (0+9*r) z=r := by
    simpa only [Nat.zero_add] using hy4
  have heE : 0+F=SevenColumn.lowDigit E r+SevenColumn.lowDigit (0+9*r) z := by
    simpa only [Nat.zero_add] using he4
  obtain ⟨hEvalue,hElow⟩ :=
    growing_source_balance 0 F r E z n (by omega) hF8 hr hE hz hn hyD heE hy5
  rw [hEvalue] at hy5 hElow he4
  have hs5 : s5=[] := by cases tail4 <;> rfl
  refine ⟨p,q,r,z,n,hp,hq,hr,hz,hn,hpq,hrq,hrz,?_,hy3,hy4,hy5,hElow,he4⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hA12,hBvalue,hCvalue,hDvalue,hEvalue]

structure MixedSixSixActualHistory
    (t L B : Nat) (d : Nat → Nat) : Prop where
  previous : FifteenZeroTwoPredecessorHistory t L d
  input_width : 7≤L
  input_bounds : 4≤B ∧ B≤17
  input_prefix : wordPrefix (columnSum d L) 6=[15,0,7,6,6,B]
  earlier : ∃ u K e J F a p q r z n,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    K=L ∧ J+1=K ∧ 6≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    F<19 ∧ 2≤F ∧ F≤8 ∧ a<2 ∧ p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧ n<2 ∧
    p≤q ∧ r≤q ∧ r≤z ∧
    wordPrefix (columnSum u K) 6=[7,10,3,3,3,F] ∧
    wordPrefix (columnSum e J) 6=[16,12,9*p,3+9*q,9*r,F+9*z] ∧
    NoOverflow [15,0,7,6,6,B] (wordPrefix (columnSum u K) 6) 0 0 ∧
    OverflowTail [10,3,3,3,F] (segment (columnSum e J) 1 5) 16 1 1 ∧
    SevenColumn.carry F a=0 ∧ B=2*F+a ∧
    SevenColumn.carry (3+9*q) r=q ∧
    SevenColumn.carry (9*r) z=r ∧
    SevenColumn.carry (F+9*z) n=z ∧
    SevenColumn.carry (F+9*z) r=z ∧
    F=SevenColumn.lowDigit (F+9*z) r+SevenColumn.lowDigit (9*r) z ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ q=1 ∧ p≤r

theorem actual_mixed_six_six_ancestor_history
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hB4 : 4≤B) (hB17 : B≤17)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,6,6,B]) :
    MixedSixSixActualHistory t L B d := by
  have hp2 : wordPrefix (columnSum d L) 2=[15,0] :=
    congrArg (fun xs : List Nat => xs.take 2) hp
  have old := actual_fifteen_zero_two_predecessor_history t L d (by omega) hd hp2
  obtain ⟨u,K,e,J,hu,he,hKL,hJK,_hJ,hnextU,hnextE,hmapU,hmapE,
    hng,hgrow,_hup2,hep2,hageU,hageE⟩ := old.2.2.2
  let a := columnSum u K
  let v := columnSum e J
  have ha : Admissible K a := canonical_admissible _ _ _ hu
  have hv : Admissible J v := canonical_admissible _ _ _ he
  have hJ6 : 6≤J := by omega
  have hip := ((mixedSixSixPrior% image_six) a K L d (by omega) hmapU).trans hp
  have hno := nongrowing_prefix a K 6 [15,0,7,6,6,B] ha (by omega) hng hip
  obtain ⟨F,b,hF,hb,hyF,heF,hup6⟩ := six_six_nongrowing_source B _ hno
  have hsum : F+b<10 := by
    unfold SevenColumn.carry at hyF
    omega
  have hlow0 : SevenColumn.lowDigit F 0=F := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero] using
      (Nat.mod_eq_of_lt (show F<10 by omega))
  have hlowb : SevenColumn.lowDigit F b=F+b := Nat.mod_eq_of_lt hsum
  rw [hlow0,hlowb] at heF
  have hbalance : B=2*F+b := by omega
  have hF2 : 2≤F := by omega
  have hF8 : F≤8 := by omega
  have hnext := ((mixedSixSixPrior% image_six) v J K u (by omega) hmapE).trans hup6
  have hhead : v 0=16 := congrArg (fun xs : List Nat => xs.headD 0) hep2
  have hsecond : v 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep2
  have htail := actual_overflowTail v J 1 5 hv (by decide) (by omega) hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns v J) 1 5) (segment v 1 5)
    (v 0) (SevenColumn.carry (v 0) 0) 1 at htail
  have hrest := congrArg List.tail hnext
  change segment (nextColumns v J) 1 5=[10,3,3,3,F] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide +kernel
  rw [hrest,hhead,hlow] at htail
  obtain ⟨p,q,r,z,n,hpbit,hq,hr,hz,hn,hpq,hrq,hrz,hs,hC,hD,hEn,hElow,hFemit⟩ :=
    growing_six_six_source F hF2 hF8 _ htail hsecond
  have hv1 : v 1=12 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hv2 : v 2=9*p := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have hv3 : v 3=3+9*q := congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have hv4 : v 4=9*r := congrArg (fun xs : List Nat => xs.getD 3 0) hs
  have hv5 : v 5=F+9*z := congrArg (fun xs : List Nat => xs.getD 4 0) hs
  have hep6 : wordPrefix v 6=[16,12,9*p,3+9*q,9*r,F+9*z] := by
    change [v 0,v 1,v 2,v 3,v 4,v 5]=[16,12,9*p,3+9*q,9*r,F+9*z]
    rw [hhead,hv1,hv2,hv3,hv4,hv5]
  have hq1 : q=1 := by
    by_cases hqone : q=1
    · exact hqone
    · have hq0 : q=0 := by omega
      have hp0 : p=0 := by omega
      have hep4 : wordPrefix v 4=[16,12,0,3] := by
        have hh : wordPrefix v 4=[16,12,9*p,3+9*q] :=
          congrArg (fun xs : List Nat => xs.take 4) hep6
        simpa only [hp0,hq0,Nat.mul_zero,Nat.add_zero] using hh
      exact False.elim (actual_sixteen_twelve_zero_three_impossible
        ((t-1)-1) J e (by omega) he hep4)
  have hpr : p≤r := by
    by_cases horder : p≤r
    · exact horder
    · have hp1 : p=1 := by omega
      have hr0 : r=0 := by omega
      have hep5 : wordPrefix v 5=[16,12,9,12,0] := by
        have hh : wordPrefix v 5=[16,12,9*p,3+9*q,9*r] :=
          congrArg (fun xs : List Nat => xs.take 5) hep6
        simpa only [hp1,hq1,hr0,Nat.mul_one,Nat.mul_zero] using hh
      exact False.elim (actual_sixteen_twelve_nine_twelve_zero_impossible
        ((t-1)-1) J e hJ6 he hep5)
  refine
    { previous := old
      input_width := hL
      input_bounds := ⟨hB4,hB17⟩
      input_prefix := hp
      earlier := ?_ }
  exact ⟨u,K,e,J,F,b,p,q,r,z,n,hu,he,hKL,hJK,hJ6,hnextU,hnextE,
    hmapU,hmapE,hng,hgrow,hF,hF2,hF8,hb,hpbit,hq,hr,hz,hn,hpq,hrq,hrz,
    hup6,hep6,hno,htail,hyF,hbalance,hC,hD,hEn,hElow,hFemit,hageU,hageE,hq1,hpr⟩

end Actual196FifteenZeroSevenSixSixAncestorHistory

#print axioms Actual196FifteenZeroSevenSixSixAncestorHistory.actual_sixteen_twelve_nine_twelve_zero_impossible
#print axioms Actual196FifteenZeroSevenSixSixAncestorHistory.actual_mixed_six_six_ancestor_history
