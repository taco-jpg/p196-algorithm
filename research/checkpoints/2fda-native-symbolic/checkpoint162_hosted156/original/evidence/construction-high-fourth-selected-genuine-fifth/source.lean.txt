import Lean
import P196.Actual196HighFourthUpperFifthGrowingFifthPorts

/-!
Select the fifth values through the SAME retained five-map ancestry.
The existing prefix and full-map transports and three-map classification
are reused without new arithmetic credit. No earlier GrowingLow assertion
or small-width case is used.
-/
namespace Actual196HighFourthSelectedGenuineFifth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound
open Actual196HighFourthUpperFifthTailRestriction
open Actual196HighFourthUpperFifthGrowingTail
open Actual196FiveFourteenGrowingFifthPorts
open Actual196HighFourthUpperFifthGrowingFifthPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "selectedFifthTailPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196HighFourthUpperFifthTailRestriction
    (`Actual196HighFourthUpperFifthTailRestriction ++ n.getId)))

private theorem growing_same_fifth_selected
    (B D U V : Nat) (hB : B=7 ∨ B=8)
    (h : OverflowTail [1,10,0,B,D] [9,0,0,U,V] 11 1 1) : U=7 ∨ U=8 ∨ U=16 ∨ U=17 := by
  have hB7 : 7≤B := by omega
  have hB8 : B≤8 := by omega
  obtain ⟨z,hz,he,tail⟩ :=
    (selectedFifthTailPrior% overflow_drop_three) 1 10 0 9 0 0 11 1 1 [B,D] [U,V] h
  have hleft : SevenColumn.lowDigit 0
      (SevenColumn.carry 0 (SevenColumn.carry 9 1))=0 := by
    decide +kernel
  rw [hleft,Nat.zero_add] at he
  have hlow : SevenColumn.lowDigit 0 z=z := by
    simpa only [SevenColumn.lowDigit, Nat.zero_add] using
      (Nat.mod_eq_of_lt (by omega : z<10))
  rw [hlow] at he
  have hz0 : z=0 := by omega
  change OverflowTail [B,D] [U,V] 0 0 z at tail
  rw [hz0] at tail
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,he0,tail0⟩ := overflow_uncons tail
  have hh0 := List.cons.inj hs0
  rw [←hh0.1] at hA he0 tail0
  rw [←hh0.2] at tail0
  obtain ⟨_A1,r,_s2,_hs1,_hA1,hr,hy1,_he1,_tail1⟩ := overflow_uncons tail0
  have hbalance := growing_source_balance 0 B 0 U p r
    (by omega) hB8 (by decide) hA hp hr hy0
    (by simpa only [Nat.zero_add] using he0) hy1
  have hpCases : p=0 ∨ p=1 := by omega
  rcases hB with h7 | h8 <;> rcases hpCases with hp0 | hp1 <;> omega

private theorem nongrowing_selected_fifth
    (U A n : Nat)
    (hU : U=7 ∨ U=8 ∨ U=16 ∨ U=17)
    (hA : A<19) (hn : n<2)
    (hy : SevenColumn.carry A n=1)
    (he : U=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A n) :
    A=13 ∨ A=17 ∨ A=18 := by
  have hquot : (A+n)/10=1 := hy
  have hsum : 10≤A+n := by omega
  have hA9 : A≠9 := by
    intro h9
    have hn1 : n=1 := by omega
    rw [h9,hn1] at he
    change U=0 at he
    omega
  have hA10 : 10≤A := by omega
  have hlow1 : SevenColumn.lowDigit A 1=A-9 := by
    unfold SevenColumn.lowDigit
    omega
  have hlown : SevenColumn.lowDigit A n=A+n-10 := by
    unfold SevenColumn.lowDigit
    omega
  rw [hlow1,hlown] at he
  rcases hU with h7 | h8 | h16 | h17 <;> omega

private theorem nongrowing_same_fifth_selected
    (U V A B : Nat) (hU : U=7 ∨ U=8 ∨ U=16 ∨ U=17)
    (h : NoOverflow [11,9,0,0,U,V] [5,14,9,9,A,B] 0 0) : A=13 ∨ A=17 ∨ A=18 := by
  obtain ⟨z,hz,he,tail⟩ :=
    (selectedFifthTailPrior% nongrowing_drop_four) 11 9 0 0 5 14 9 9 [U,V] [A,B] h
  have hleft : SevenColumn.lowDigit 9
      (SevenColumn.carry 9
        (SevenColumn.carry 14 (SevenColumn.carry 5 0)))=0 := by
    decide +kernel
  rw [hleft,Nat.zero_add] at he
  have hz1 : z=1 := by
    have hcases : z=0 ∨ z=1 := by omega
    rcases hcases with hzero | hone
    · rw [hzero] at he
      change 0=9 at he
      omega
    · exact hone
  change NoOverflow [U,V] [A,B] 1 z at tail
  rw [hz1] at tail
  obtain ⟨p,n,hA,_hB,hp,_hn,hyA,heA,_hyB,_heB⟩ :=
    (selectedFifthTailPrior% nongrowing_two_cells) U V A B 1 1 tail

  exact nongrowing_selected_fifth U A p hU hA hp hyA heA

theorem same_chain_fifth_selected
    (t L H K : Nat) (d a b c e f : Nat → Nat)
    (hL : 7≤L) (hH : 13≤H)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,H])
    (ha : SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3])
    (hb : SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1])
    (hc : SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0])
    (he : Canonical (orbit 196 (t-1-1-1-1)) e K)
    (hKL : K+1=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i)
    (hgrow : DecimalDigits.carry (columnSum e K) K=1)
    (hep : wordPrefix (columnSum e K) 4=[11,9,0,0])
    (hf : SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9]) :
    columnSum f K 4=13 ∨ columnSum f K 4=17 ∨ columnSum f K 4=18 := by
  have hpa := (selectedFifthTailPrior% prefix_six_of_four) (columnSum a L) 8 6 0 3 ha.2.2.2.2.2.2.1
  have hpb := (selectedFifthTailPrior% prefix_six_of_four) (columnSum b L) 4 3 0 1 hb.2.2.2.2.2.2.1
  have hpc := (selectedFifthTailPrior% prefix_six_of_four) (columnSum c L) 2 1 10 0 hc.2.2.2.2.2.2.1
  have hpe := (selectedFifthTailPrior% prefix_six_of_four) (columnSum e K) 11 9 0 0 hep
  have hpf := (selectedFifthTailPrior% prefix_six_of_four) (columnSum f K) 5 14 9 9 hf.2.2.2.2.2.2.1
  have hnoa := (selectedFifthTailPrior% same_step_six_relation) t L d a
    [16,12,0,7] [8,6,0,3] _ _ (by omega) ha hp hpa
  have hnob := (selectedFifthTailPrior% same_step_six_relation) (t-1) L a b
    [8,6,0,3] [4,3,0,1] _ _ (by omega) hb hpa hpb
  have hnoc := (selectedFifthTailPrior% same_step_six_relation) (t-1-1) L b c
    [4,3,0,1] [2,1,10,0] _ _ (by omega) hc hpb hpc
  have hcases := (selectedFifthTailPrior% nongrowing_three_maps_fifth) H
    (columnSum a L 4) (columnSum a L 5)
    (columnSum b L 4) (columnSum b L 5)
    (columnSum c L 4) (columnSum c L 5) hH hnoa hnob hnoc
  have hK : 6≤K := by omega
  have hq : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have hnext := ((upperThirdPrior% image_six)
    (columnSum e K) K L c (by omega) hmap).trans hpc
  have htail := actual_overflowTail (columnSum e K) K 1 5 hq
    (by decide) hK hgrow
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,hgrow] at htail
  change OverflowTail (segment (nextColumns (columnSum e K) K) 1 5)
    (segment (columnSum e K) 1 5) (columnSum e K 0)
    (SevenColumn.carry (columnSum e K 0) 0) 1 at htail
  have hhead : columnSum e K 0=11 :=
    congrArg (fun xs : List Nat => xs.headD 0) hep
  have hrest := congrArg List.tail hnext
  change segment (nextColumns (columnSum e K) K) 1 5=
    [1,10,0,columnSum c L 4,columnSum c L 5] at hrest
  have hsource := congrArg List.tail hpe
  change segment (columnSum e K) 1 5=
    [9,0,0,columnSum e K 4,columnSum e K 5] at hsource
  rw [hrest,hsource,hhead] at htail
  change OverflowTail [1,10,0,columnSum c L 4,columnSum c L 5]
    [9,0,0,columnSum e K 4,columnSum e K 5] 11 1 1 at htail
  have heCases := growing_same_fifth_selected
    (columnSum c L 4) (columnSum c L 5)
    (columnSum e K 4) (columnSum e K 5) hcases htail
  have hnof := (selectedFifthTailPrior% same_step_six_relation) (t-1-1-1-1) K e f
    [11,9,0,0] [5,14,9,9] _ _ hK hf hpe hpf
  exact nongrowing_same_fifth_selected
    (columnSum e K 4) (columnSum e K 5)
    (columnSum f K 4) (columnSum f K 5) heCases hnof

theorem same_chain_genuine_fifth_selected
    (t L H K : Nat) (d a b c e f : Nat → Nat)
    (hL : 7≤L) (hH : 13≤H)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,H])
    (ha : SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3])
    (hb : SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1])
    (hc : SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0])
    (he : Canonical (orbit 196 (t-1-1-1-1)) e K)
    (hKL : K+1=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i)
    (hgrow : DecimalDigits.carry (columnSum e K) K=1)
    (hep : wordPrefix (columnSum e K) 4=[11,9,0,0])
    (hf : SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9])
    (q : Nat → Nat) (J : Nat)
    (hq : Canonical (orbit 196 (t-1-1-1-1-1-1)) q J)
    (hqw : nextWidth (columnSum q J) J=K)
    (hqmap : ∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i)
    (hqgrow : DecimalDigits.carry (columnSum q J) J=1) :
    (columnSum f K 4=13 ∨ columnSum f K 4=17 ∨ columnSum f K 4=18) ∧
    5≤J ∧ J+1=K ∧ wordPrefix (columnSum q J) 4=[14,18,0,18] ∧
    DecimalDigits.carry (columnSum q J) 5=
      DecimalDigits.carry (columnSum q J) (J-4) ∧
    ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧
        (columnSum q J 4=4 ∨ columnSum q J 4=8) ∧
        columnSum f K 4=columnSum q J 4+9) ∨
     (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧
        (columnSum q J 4=13 ∨ columnSum q J 4=17 ∨ columnSum q J 4=18) ∧
        columnSum f K 4=columnSum q J 4)) := by
  have hselected := same_chain_fifth_selected t L H K d a b c e f
    hL hH hp ha hb hc he hKL hmap hgrow hep hf
  have hK6 : 6≤K := by omega
  have hports := same_actual_five_fourteen_growing_fifth_ports
    (t-1-1-1-1-1) K J f q hK6 hq hqw hqmap hqgrow
    hf.2.2.2.2.2.2.1 (by omega)
  refine ⟨hselected,hports.1,hports.2.1,hports.2.2.1,hports.2.2.2.1,?_⟩
  rcases hports.2.2.2.2.1 with ⟨hz,hC4,hC8,hvalue⟩ | ⟨hz,hC13,hC18,hvalue⟩
  · exact Or.inl ⟨hz,by omega,hvalue⟩
  · exact Or.inr ⟨hz,by omega,hvalue⟩

def SixteenTwelveSelectedFifthAncestors
    (t L H : Nat) (d : Nat → Nat) : Prop :=
  SixteenTwelveHighSixthGrowingFifthPortAncestors t L H d ∧
  SixteenTwelveHighSixthGrowingTailAncestors t L H d ∧
  SixteenTwelveHighSixthActualAncestors t L H d ∧
  ∃ a b c e K f,
    SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3] ∧
    SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1] ∧
    SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0] ∧
    Canonical (orbit 196 (t-1-1-1-1)) e K ∧ 5≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[11,9,0,0] ∧
    OverflowTail [1,10,0] (segment (columnSum e K) 1 3) 11 1 1 ∧
    SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9] ∧
    FiveFourteenIncomingHistory (t-1-1-1-1-1) K f ∧
    t-1<t ∧ t-1-1<t-1 ∧ t-1-1-1<t-1-1 ∧
    t-1-1-1-1<t-1-1-1 ∧ t-1-1-1-1-1<t-1-1-1-1 ∧
    7≤L ∧ 6≤K ∧ 13≤columnSum f K 4 ∧
    FiveFourteenUpperFifthTailIncomingHistory (t-1-1-1-1-1) K f ∧
    FiveFourteenGenuineGrowingTailHistory (t-1-1-1-1-1) K f ∧
    FiveFourteenGenuineGrowingFifthPortHistory (t-1-1-1-1-1) K f ∧
    (columnSum f K 4=13 ∨ columnSum f K 4=17 ∨ columnSum f K 4=18) ∧
    (∀ q J,
      Canonical (orbit 196 (t-1-1-1-1-1-1)) q J →
      nextWidth (columnSum q J) J=K →
      (∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i) →
      DecimalDigits.carry (columnSum q J) J=1 →
      5≤J ∧ J+1=K ∧ wordPrefix (columnSum q J) 4=[14,18,0,18] ∧
      DecimalDigits.carry (columnSum q J) 5=
        DecimalDigits.carry (columnSum q J) (J-4) ∧
      ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧
          (columnSum q J 4=4 ∨ columnSum q J 4=8) ∧
          columnSum f K 4=columnSum q J 4+9) ∨
       (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧
          (columnSum q J 4=13 ∨ columnSum q J 4=17 ∨ columnSum q J 4=18) ∧
          columnSum f K 4=columnSum q J 4)))

theorem refine_sixteen_twelve_selected_fifth
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveHighSixthGrowingFifthPortAncestors t L H d) :
    SixteenTwelveSelectedFifthAncestors t L H d := by
  have hcopy := old
  obtain ⟨previousGrowing,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,
    htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,
    hftail,hgenuine,hports⟩ := hcopy
  have hH : 13≤H := previous.2.1
  have hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,H] := previous.2.2.1
  have hselected := same_chain_fifth_selected t L H K d a b c e f
    hL7 hH hp ha hb hc he hKL hmap hgrow hep hf
  refine ⟨old,previousGrowing,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,
    htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,
    hftail,hgenuine,hports,hselected,?_⟩
  intro q J hq hqw hqmap hqgrow
  exact (same_chain_genuine_fifth_selected t L H K d a b c e f
    hL7 hH hp ha hb hc he hKL hmap hgrow hep hf q J hq hqw hqmap hqgrow).2

def HighFourthSelectedFifthHistory
    (t L b p : Nat) (d : Nat → Nat) : Prop :=
  HighFourthUpperFifthGrowingFifthPortHistory t L b p d ∧
  HighFourthUpperFifthGrowingTailHistory t L b p d ∧
  HighFourthUpperFifthTailHistory t L b p d ∧
  ∃ u K e J F,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    9≤L ∧ K=L ∧ J+1=K ∧ 8≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    wordPrefix (columnSum u K) 6=[7,10,3,7,17,F] ∧
    wordPrefix (columnSum e J) 6=[16,12,0,7,9,F+10] ∧
    ((p=0 ∧ F=3) ∨ (p=1 ∧ b=0 ∧ F=7) ∨ (p=1 ∧ b=1 ∧ F=8)) ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    SixteenTwelveZeroSevenActualAncestors ((t-1)-1) J e ∧
    SixteenTwelveHighSixthActualAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveHighSixthGrowingTailAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveHighSixthGrowingFifthPortAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveSelectedFifthAncestors ((t-1)-1) J (F+10) e

theorem refine_high_fourth_selected_fifth
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthUpperFifthGrowingFifthPortHistory t L b p d) :
    HighFourthSelectedFifthHistory t L b p d := by
  have hcopy := old
  obtain ⟨previousGrowing,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,
    hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,hgenuine,hports⟩ := hcopy
  have hnew := refine_sixteen_twelve_selected_fifth ((t-1)-1) J (F+10) e hports
  exact ⟨old,previousGrowing,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,
    hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,hgenuine,hports,hnew⟩

theorem actual_fifteen_zero_seven_high_fourth_selected_fifth
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthSelectedFifthHistory t L b p d := by
  have old := actual_fifteen_zero_seven_high_fourth_growing_fifth_ports
    t L b p d hL hb hpbit hd hp
  exact refine_high_fourth_selected_fifth t L b p d old

end Actual196HighFourthSelectedGenuineFifth

#print axioms Actual196HighFourthSelectedGenuineFifth.same_chain_fifth_selected
#print axioms Actual196HighFourthSelectedGenuineFifth.same_chain_genuine_fifth_selected
#print axioms Actual196HighFourthSelectedGenuineFifth.refine_sixteen_twelve_selected_fifth
#print axioms Actual196HighFourthSelectedGenuineFifth.refine_high_fourth_selected_fifth
#print axioms Actual196HighFourthSelectedGenuineFifth.actual_fifteen_zero_seven_high_fourth_selected_fifth
