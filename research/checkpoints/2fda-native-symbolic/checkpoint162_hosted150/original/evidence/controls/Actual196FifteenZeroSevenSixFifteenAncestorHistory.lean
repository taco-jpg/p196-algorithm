import Lean
import P196.Actual196FifteenZeroSevenMixedSixthBounds
import P196.Actual196SixteenTwelveZeroThreeObstruction

/-!
SAME actual predecessor refinement of the mixed [15,0,7,6,15,B] row.
The existing complete [15,0] history and the mixed-sixth source extraction
are retained. The new actual guard removes only the lower fourth-bit arm.
-/
namespace Actual196FifteenZeroSevenSixFifteenAncestorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TwelveTwelveUpperFifthThirdOneAncestry
open Actual196FifteenZeroSixteenSixNineObstruction
open Actual196SixteenTwelveZeroThreeObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "mixedSixFifteenPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenZeroSevenMixedSixthBounds
    (`Actual196FifteenZeroSevenMixedSixthBounds ++ n.getId)))

private theorem growing_six_fifteen_source
    (F : Nat) (s : List Nat)
    (h : OverflowTail [10,3,3,7,F] s 16 1 1)
    (hs : s.headD 0=12) :
    ∃ p q r z E n,
      p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧ E<19 ∧ n<2 ∧ p≤q ∧
      s=[12,9*p,3+9*q,4+9*r,E] ∧
      SevenColumn.carry (3+9*q) r=q ∧
      SevenColumn.carry (4+9*r) z=r ∧
      SevenColumn.carry E n=z ∧
      F=SevenColumn.lowDigit E r+SevenColumn.lowDigit (4+9*r) z := by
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
  obtain ⟨hBvalue,hBlow,horder⟩ :=
    (kOneMainAccepted% three_after_twelve_source) B p q hB hp hq hy2 he1
  rw [hBlow] at he2 he3 he4
  rw [hBvalue] at he2
  obtain ⟨hCvalue,hClow⟩ :=
    (kOneMainAccepted% small_after_zero_nine_source) 3 C p q r
      (by decide) (by decide) hC hp hq hr horder hy3 he2
  rw [hClow,hCvalue] at he3
  rw [hCvalue] at hy3
  rw [hClow] at he4
  obtain ⟨hDvalue,hDlow⟩ :=
    growing_source_balance 3 4 q D r z
      (by decide) (by decide) hq hD hr hz hy3 he3 hy4
  rw [hDlow,hDvalue] at he4
  rw [hDvalue] at hy4
  have hs5 : s5=[] := by cases tail4 <;> rfl
  refine ⟨p,q,r,z,E,n,hp,hq,hr,hz,hE,hn,horder,?_,hy3,hy4,hy5,he4⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hA12,hBvalue,hCvalue,hDvalue]

structure MixedSixFifteenActualHistory
    (t L B : Nat) (d : Nat → Nat) : Prop where
  previous : FifteenZeroTwoPredecessorHistory t L d
  input_width : 7≤L
  input_prefix : wordPrefix (columnSum d L) 6=[15,0,7,6,15,B]
  earlier : ∃ u K e J F a p q r z E n,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    K=L ∧ J+1=K ∧ 6≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    F<19 ∧ a<2 ∧ p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧ E<19 ∧ n<2 ∧ p≤q ∧
    wordPrefix (columnSum u K) 6=[7,10,3,3,7,F] ∧
    wordPrefix (columnSum e J) 6=[16,12,9*p,3+9*q,4+9*r,E] ∧
    NoOverflow [15,0,7,6,15,B] (wordPrefix (columnSum u K) 6) 0 0 ∧
    OverflowTail [10,3,3,7,F] (segment (columnSum e J) 1 5) 16 1 1 ∧
    SevenColumn.carry F a=1 ∧
    B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F a ∧
    SevenColumn.carry (3+9*q) r=q ∧
    SevenColumn.carry (4+9*r) z=r ∧
    SevenColumn.carry E n=z ∧
    F=SevenColumn.lowDigit E r+SevenColumn.lowDigit (4+9*r) z ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ q=1

theorem actual_mixed_six_fifteen_ancestor_history
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,6,15,B]) :
    MixedSixFifteenActualHistory t L B d := by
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
  have hip := ((mixedSixFifteenPrior% image_six) a K L d (by omega) hmapU).trans hp
  have hno := nongrowing_prefix a K 6 [15,0,7,6,15,B] ha (by omega) hng hip
  obtain ⟨F,b,hF,hb,hyF,heF,hup6⟩ :=
    (mixedSixFifteenPrior% six_fifteen_nongrowing_source) B _ hno
  have hnext := ((mixedSixFifteenPrior% image_six) v J K u (by omega) hmapE).trans hup6
  have hhead : v 0=16 := congrArg (fun xs : List Nat => xs.headD 0) hep2
  have hsecond : v 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) hep2
  have htail := actual_overflowTail v J 1 5 hv (by decide) (by omega) hgrow
  have hidx : J-1+1=J := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns v J) 1 5) (segment v 1 5)
    (v 0) (SevenColumn.carry (v 0) 0) 1 at htail
  have hrest := congrArg List.tail hnext
  change segment (nextColumns v J) 1 5=[10,3,3,7,F] at hrest
  have hlow : SevenColumn.carry 16 0=1 := by decide +kernel
  rw [hrest,hhead,hlow] at htail
  obtain ⟨p,q,r,z,E,n,hpbit,hq,hr,hz,hE,hn,hpq,hs,hC,hD,hEn,hFemit⟩ :=
    growing_six_fifteen_source F _ htail hsecond
  have hv1 : v 1=12 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hv2 : v 2=9*p := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have hv3 : v 3=3+9*q := congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have hv4 : v 4=4+9*r := congrArg (fun xs : List Nat => xs.getD 3 0) hs
  have hv5 : v 5=E := congrArg (fun xs : List Nat => xs.getD 4 0) hs
  have hep6 : wordPrefix v 6=[16,12,9*p,3+9*q,4+9*r,E] := by
    change [v 0,v 1,v 2,v 3,v 4,v 5]=[16,12,9*p,3+9*q,4+9*r,E]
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
  refine
    { previous := old
      input_width := hL
      input_prefix := hp
      earlier := ?_ }
  exact ⟨u,K,e,J,F,b,p,q,r,z,E,n,hu,he,hKL,hJK,hJ6,hnextU,hnextE,
    hmapU,hmapE,hng,hgrow,hF,hb,hpbit,hq,hr,hz,hE,hn,hpq,hup6,hep6,
    hno,htail,hyF,heF,hC,hD,hEn,hFemit,hageU,hageE,hq1⟩

end Actual196FifteenZeroSevenSixFifteenAncestorHistory

#print axioms Actual196FifteenZeroSevenSixFifteenAncestorHistory.actual_mixed_six_fifteen_ancestor_history
