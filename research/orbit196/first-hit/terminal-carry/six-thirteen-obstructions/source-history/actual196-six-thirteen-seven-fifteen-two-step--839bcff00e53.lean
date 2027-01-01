import Lean
import P196.Actual196SixThirteenOneNineFirstFamily
import P196.Actual196TwelveTwelveSixteenFifteenTenObstruction

/-!
Two further SAME actual predecessors of [6,13,9,7,7,15].
Existing full-tail transport and actual fifth-column restrictions are reused.
The selected [12,12,6,16,15,10] arm is removed only by its exact actual
obstruction; the other three six-prefix alternatives remain open.
-/
namespace Actual196SixThirteenSevenFifteenTwoStep

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwelveTwelveLowFifthRestriction
open Actual196TwelveThreeLowFifthObstruction
open Actual196SixThirteenOneNineFirstFamily
open Actual196TwelveTwelveSixteenFifteenTenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sevenFifteenFirst%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196SixThirteenOneNineFirstFamily
    (`Actual196SixThirteenOneNineFirstFamily ++ n.getId)))

private theorem extend_six
    (q : Nat → Nat) (A B C D E F : Nat)
    (hp : wordPrefix q 6=[A,B,C,D,E,F]) :
    wordPrefix q 7=[A,B,C,D,E,F,q 6] := by
  have h0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : q 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : q 2=C := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 : q 3=D := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 : q 4=E := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 : q 5=F := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  change [q 0,q 1,q 2,q 3,q 4,q 5,q 6]=[A,B,C,D,E,F,q 6]
  rw [h0,h1,h2,h3,h4,h5]

private theorem seven_fifteen_nongrowing_tail
    (C : Nat) (s : List Nat) (h : NoOverflow [7,15,C] s 1 1) :
    ∃ rest, s=13::7::rest ∧ NoOverflow [C] rest 0 0 := by
  obtain ⟨A,z,s1,hs0,hA,hz,hy,he,tail0⟩ := nongrowing_uncons h
  have hfirst : A=13 ∧ z=0 ∧ SevenColumn.carry A 1=1 := by
    exact nongrowing_inverse_unique 7 A 1 1 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy he
  rw [hfirst.2.2,hfirst.2.1] at tail0
  obtain ⟨B,w,s2,hs1,hB,hw,hyB,heB,tail1⟩ := nongrowing_uncons tail0
  have hsecond : B=7 ∧ w=0 ∧ SevenColumn.carry B 1=0 := by
    exact nongrowing_inverse_unique 15 B 1 0 w
      (by decide) (by decide) (by decide) hB (by decide) hw hyB heB
  rw [hsecond.2.2,hsecond.2.1] at tail1
  refine ⟨s2,?_,tail1⟩
  rw [hs0,hs1,hfirst.1,hsecond.1]

private theorem thirteen_seven_growing_full_tail
    (C : Nat) (s : List Nat)
    (h : OverflowTail [6,9,13,13,7,C] s 12 1 1) :
    ∃ p q r a b rest, p<2 ∧ q<2 ∧ r<2 ∧ a<2 ∧ b<2 ∧
      s=[3+9*p,6+9*q,7+9*r,6+9*a,1+9*b]++rest ∧
      OverflowTail [C] rest (1+9*b) b b := by
  obtain ⟨p,q,r,a,s5,hp,hq,hr,ha,hs,htail⟩ :=
    (sevenFifteenFirst% growing_initial_full_tail)
      6 7 C (by decide) (by decide) s h
  obtain ⟨A,b,s6,hs5,hA,hb,hy,he,tail0⟩ := overflow_uncons htail
  obtain ⟨_B,z,_s7,_hs6,_hB,hz,hyNext,_heNext,_tailNext⟩ :=
    overflow_uncons tail0
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 6 1 a A b z
    (by decide) (by decide) ha hA hb hz hy he hyNext
  rw [hAlow,hAeq] at tail0
  refine ⟨p,q,r,a,b,s6,hp,hq,hr,ha,hb,?_,tail0⟩
  rw [hs,hs5,hAeq]
  all_goals rfl

private theorem actual_three_six_thirteen_seven_incoming
    (t L : Nat) (d : Nat → Nat) (hL : 9≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[3,6,9,13,13,7]) :
    ∃ e K q r a b,
      Canonical (orbit 196 (t-1)) e K ∧ 8≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      q<2 ∧ r<2 ∧ a<2 ∧ b<2 ∧
      wordPrefix (columnSum e K) 6=[12,12,6+9*q,7+9*r,6+9*a,1+9*b] ∧
      OverflowTail [6,9,13,13,7,columnSum d L 6]
        (segment (columnSum e K) 1 6) 12 1 1 ∧
      ((q=0 ∧ r=1 ∧ a=1 ∧ b=0) ∨ (q=1 ∧ r=0 ∧ a=0)) ∧ t-1<t := by
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[3,6,9,13] at hp4
  obtain ⟨e,K,he,_hK,hKL,hnext,hmap,hgrow,hage⟩ :=
    (firstFamilySelected% actual_three_six_growing_predecessor)
      t L d (by omega) hd hp4
  let v := columnSum e K
  have hva : Admissible K v := canonical_admissible _ _ _ he
  have hp7 := extend_six (columnSum d L) 3 6 9 13 13 7 hp
  have hip7 := ((firstFamilySelected% image_seven) v K L d (by omega) hmap).trans hp7
  have hip4 := congrArg (fun xs : List Nat => xs.take 4) hip7
  change wordPrefix (nextColumns v K) 4=[3,6,9,13] at hip4
  have hzero := (growing_four_frame 3 6 9 13 (by decide) (by decide)
    v K hva (by omega) hgrow hip4).1
  have htail := (firstFamilySelected% three_six_growing_seven_tail)
    13 7 (columnSum d L 6) K v hva (by omega) hgrow hip7
  obtain ⟨p,q,r,a,b,_rest,hpBit,hq,hr,ha,hb,hs,_hrest⟩ :=
    thirteen_seven_growing_full_tail (columnSum d L 6) _ htail
  have h1 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have h2 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have h3 := congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have h4 := congrArg (fun xs : List Nat => xs.getD 3 0) hs
  have h5 := congrArg (fun xs : List Nat => xs.getD 4 0) hs
  change v 1=3+9*p at h1
  change v 2=6+9*q at h2
  change v 3=7+9*r at h3
  change v 4=6+9*a at h4
  change v 5=1+9*b at h5
  have hprefix : wordPrefix v 6=[12,3+9*p,6+9*q,7+9*r,6+9*a,1+9*b] := by
    change [v 0,v 1,v 2,v 3,v 4,v 5]=[12,3+9*p,6+9*q,7+9*r,6+9*a,1+9*b]
    rw [hzero,h1,h2,h3,h4,h5]
  have hp1 : p=1 := by
    by_cases h : p=1
    · exact h
    · have hp0 : p=0 := by omega
      have hfive := congrArg (fun xs : List Nat => xs.take 5) hprefix
      change wordPrefix v 5=[12,3+9*p,6+9*q,7+9*r,6+9*a] at hfive
      have hbad : wordPrefix v 5=[12,3,6+9*q,7+9*r,6+9*a] := by
        simpa only [hp0,Nat.mul_zero,Nat.add_zero] using hfive
      exact False.elim (actual_twelve_three_low_fifth_impossible
        (t-1) K q r (6+9*a) e (by omega) hq hr (by omega) (by omega) he hbad)
  have hfinal : wordPrefix v 6=[12,12,6+9*q,7+9*r,6+9*a,1+9*b] := by
    simpa only [hp1,Nat.mul_one,Nat.reduceAdd] using hprefix
  have hfive := congrArg (fun xs : List Nat => xs.take 5) hfinal
  change wordPrefix v 5=[12,12,6+9*q,7+9*r,6+9*a] at hfive
  have hcases := actual_twelve_twelve_low_fifth_restriction
    (t-1) K q r (6+9*a) e (by omega) hq hr (by omega) (by omega) he hfive
  have hselected : (q=0 ∧ r=1 ∧ a=1 ∧ b=0) ∨ (q=1 ∧ r=0 ∧ a=0) := by
    rcases hcases with hlow | hhigh
    · obtain ⟨hq0,hr1,hlarge⟩ := hlow
      have ha1 : a=1 := by omega
      have hb0 : b=0 := by
        by_cases hb1 : b=1
        · have hbad : wordPrefix v 6=[12,12,6,16,15,10] := by
            simpa only [hq0,hr1,ha1,hb1,Nat.mul_zero,Nat.mul_one,
              Nat.add_zero,Nat.reduceAdd] using hfinal
          exact False.elim (actual_twelve_twelve_six_sixteen_fifteen_ten_impossible
            (t-1) K e (by omega) he hbad)
        · omega
      exact Or.inl ⟨hq0,hr1,ha1,hb0⟩
    · obtain ⟨hq1,hr0,hsmall⟩ := hhigh
      have ha0 : a=0 := by omega
      exact Or.inr ⟨hq1,hr0,ha0⟩
  exact ⟨e,K,q,r,a,b,he,by omega,hKL,hnext,hmap,hgrow,
    hq,hr,ha,hb,hfinal,htail,hselected,hage⟩

def SevenFifteenTwoStepActualHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 9≤L ∧
  wordPrefix (columnSum d L) 6=[6,13,9,7,7,15] ∧
  ∃ u K v J q r a b,
    Canonical (orbit 196 (t-1)) u K ∧ K=L ∧
    Canonical (orbit 196 ((t-1)-1)) v J ∧ 8≤J ∧ J+1=K ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum v J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum v J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum v J) J=1 ∧
    q<2 ∧ r<2 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum u K) 6=[3,6,9,13,13,7] ∧
    wordPrefix (columnSum v J) 6=[12,12,6+9*q,7+9*r,6+9*a,1+9*b] ∧
    NoOverflow [6,13,9,7,7,15,columnSum d L 6]
      (wordPrefix (columnSum u K) 7) 0 0 ∧
    OverflowTail [6,9,13,13,7,columnSum u K 6]
      (segment (columnSum v J) 1 6) 12 1 1 ∧
    ((q=0 ∧ r=1 ∧ a=1 ∧ b=0) ∨ (q=1 ∧ r=0 ∧ a=0)) ∧
    t-1<t ∧ (t-1)-1<t-1

theorem actual_six_thirteen_seven_fifteen_two_step
    (t L : Nat) (d : Nat → Nat) (hL : 9≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[6,13,9,7,7,15]) :
    SevenFifteenTwoStepActualHistory t L d := by
  have hp7 := extend_six (columnSum d L) 6 13 9 7 7 15 hp
  obtain ⟨u,K,hu,hKL,hng,hmap,hno,hfour,hageU⟩ :=
    (firstFamilySelected% actual_low_fifth_nongrowing_seven)
      t L 7 15 (columnSum d L 6) d (by omega) (by decide) hd hp7
  obtain ⟨rest,hs,htail⟩ :=
    (firstFamilySelected% selected_nongrowing_tail)
      (columnSum u K) [7,15,columnSum d L 6] hno hfour
  obtain ⟨_tail,hrest,_hrest⟩ :=
    seven_fifteen_nongrowing_tail (columnSum d L 6) rest htail
  rw [hrest] at hs
  have hpU := congrArg (fun xs : List Nat => xs.take 6) hs
  change wordPrefix (columnSum u K) 6=[3,6,9,13,13,7] at hpU
  have hnextU : nextWidth (columnSum u K) K=L := by
    change (if DecimalDigits.carry (columnSum u K) K=0 then K else K+1)=L
    rw [if_pos hng]
    exact hKL
  obtain ⟨v,J,q,r,a,b,hv,hJ,hJK,hnextV,hmapV,hgrow,
    hq,hr,ha,hb,hpV,hgTail,hcases,hageV⟩ :=
    actual_three_six_thirteen_seven_incoming (t-1) K u (by omega) hu hpU
  exact ⟨hd,hL,hp,u,K,v,J,q,r,a,b,hu,hKL,hv,hJ,hJK,
    hnextU,hnextV,hmap,hmapV,hng,hgrow,hq,hr,ha,hb,hpU,hpV,
    hno,hgTail,hcases,hageU,hageV⟩

end Actual196SixThirteenSevenFifteenTwoStep

#print axioms Actual196SixThirteenSevenFifteenTwoStep.actual_six_thirteen_seven_fifteen_two_step
