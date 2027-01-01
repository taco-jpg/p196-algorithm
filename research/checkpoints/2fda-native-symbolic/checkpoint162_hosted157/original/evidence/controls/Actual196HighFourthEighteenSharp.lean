import Lean
import P196.Actual196HighFourthUpperFifthGrowingFifthPorts

/-!
The H=18 arm of the SAME retained five-map ancestry has four possible
fifth/sixth pairs at its [5,14,9,9] ancestor. This strengthens the original
actual-history branch at arbitrary width. All original maps, modes, strict
ages and alternative histories are retained. No earlier GrowingLow or
shifted FirstHitSegment is introduced.
-/
namespace Actual196HighFourthEighteenSharp

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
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

macro "eighteenTailPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196HighFourthUpperFifthTailRestriction
    (`Actual196HighFourthUpperFifthTailRestriction ++ n.getId)))

private theorem nongrowing_nine_eighteen
    (A B : Nat) (h : NoOverflow [9,18] [A,B] 0 1) :
    A=14 ∧ B=18 := by
  obtain ⟨z,n,hA,hB,hz,hn,hyA,heA,hyB,heB⟩ :=
    (eighteenTailPrior% nongrowing_two_cells) 9 18 A B 0 1 h
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyA heA hyB heB
  constructor <;> omega

private theorem nongrowing_fourteen_eighteen
    (A B : Nat) (h : NoOverflow [14,18] [A,B] 0 1) :
    A=17 ∧ B=8 := by
  obtain ⟨z,n,hA,hB,hz,hn,hyA,heA,hyB,heB⟩ :=
    (eighteenTailPrior% nongrowing_two_cells) 14 18 A B 0 1 h
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyA heA hyB heB
  constructor <;> omega

private theorem nongrowing_seventeen_eight
    (A B : Nat) (h : NoOverflow [17,8] [A,B] 0 0) :
    A=8 ∧ B=14 := by
  obtain ⟨z,n,hA,hB,hz,hn,hyA,heA,hyB,heB⟩ :=
    (eighteenTailPrior% nongrowing_two_cells) 17 8 A B 0 0 h
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyA heA hyB heB
  constructor <;> omega

private theorem three_maps_eighteen
    (A B C D E F : Nat)
    (h0 : NoOverflow [16,12,0,7,9,18] [8,6,0,3,A,B] 0 0)
    (h1 : NoOverflow [8,6,0,3,A,B] [4,3,0,1,C,D] 0 0)
    (h2 : NoOverflow [4,3,0,1,C,D] [2,1,10,0,E,F] 0 0) :
    A=14 ∧ B=18 ∧ C=17 ∧ D=8 ∧ E=8 ∧ F=14 := by
  obtain ⟨z0,hz0,he0,tail0⟩ :=
    (eighteenTailPrior% nongrowing_drop_four)
      16 12 0 7 8 6 0 3 [9,18] [A,B] h0
  have hz01 : z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he0
    omega
  change NoOverflow [9,18] [A,B] 0 z0 at tail0
  rw [hz01] at tail0
  rcases nongrowing_nine_eighteen A B tail0 with ⟨rfl,rfl⟩
  obtain ⟨z1,hz1,he1,tail1⟩ :=
    (eighteenTailPrior% nongrowing_drop_four)
      8 6 0 3 4 3 0 1 [14,18] [C,D] h1
  have hz11 : z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he1
    omega
  change NoOverflow [14,18] [C,D] 0 z1 at tail1
  rw [hz11] at tail1
  rcases nongrowing_fourteen_eighteen C D tail1 with ⟨rfl,rfl⟩
  obtain ⟨z2,hz2,he2,tail2⟩ :=
    (eighteenTailPrior% nongrowing_drop_four)
      4 3 0 1 2 1 10 0 [17,8] [E,F] h2
  have hz20 : z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he2
    omega
  change NoOverflow [17,8] [E,F] 0 z2 at tail2
  rw [hz20] at tail2
  rcases nongrowing_seventeen_eight E F tail2 with ⟨rfl,rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem growing_eight_fourteen
    (U V : Nat)
    (h : OverflowTail [1,10,0,8,14] [9,0,0,U,V] 11 1 1) :
    (U=8 ∨ U=17) ∧ (V=6 ∨ V=15) := by
  obtain ⟨z,hz,he,tail⟩ :=
    (eighteenTailPrior% overflow_drop_three) 1 10 0 9 0 0 11 1 1 [8,14] [U,V] h
  have hz0 : z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he
    omega
  change OverflowTail [8,14] [U,V] 0 0 z at tail
  rw [hz0] at tail
  obtain ⟨a,p,s1,hs0,ha,hp,_hy0,he0,tail0⟩ := overflow_uncons tail
  have hh0 := List.cons.inj hs0
  rw [←hh0.1] at ha he0 tail0
  rw [←hh0.2] at tail0
  obtain ⟨b,n,s2,hs1,hb,hn,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hh1 := List.cons.inj hs1
  rw [←hh1.1] at hb he1 tail1
  rw [←hh1.2] at tail1
  have hterm : ∃ r, r<2 ∧ SevenColumn.carry V r=n := by
    cases tail1 with
    | nil terminal => exact terminal
  obtain ⟨r,hr,hterminal⟩ := hterm
  have hU :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      0 8 0 U p n (by decide) (by decide) (by decide)
      ha hp hn _hy0 he0 hy1
  rw [hU.1] at hy1
  rw [hU.2,hU.1] at he1
  have hV :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      8 6 p V n r (by decide) (by decide)
      hp hb hn hr hy1 he1 hterminal
  constructor <;> omega

private theorem nongrowing_selected_pairs
    (U V A B : Nat)
    (hU : U=8 ∨ U=17) (hV : V=6 ∨ V=15)
    (h : NoOverflow [11,9,0,0,U,V] [5,14,9,9,A,B] 0 0) :
    (A=13 ∧ (B=12 ∨ B=17)) ∨ (A=18 ∧ (B=2 ∨ B=7)) := by
  obtain ⟨z,hz,he,tail⟩ :=
    (eighteenTailPrior% nongrowing_drop_four)
      11 9 0 0 5 14 9 9 [U,V] [A,B] h
  have hz1 : z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he
    omega
  change NoOverflow [U,V] [A,B] 1 z at tail
  rw [hz1] at tail
  obtain ⟨p,n,hA,hB,hp,hn,hyA,heA,hyB,heB⟩ :=
    (eighteenTailPrior% nongrowing_two_cells) U V A B 1 1 tail
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyA heA hyB heB <;> omega

theorem same_chain_eighteen_sharp
    (t L K : Nat) (d a b c e f : Nat → Nat)
    (hL : 7≤L)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,18])
    (ha : SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3])
    (hb : SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1])
    (hc : SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0])
    (he : Canonical (orbit 196 (t-1-1-1-1)) e K)
    (hKL : K+1=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i)
    (hgrow : DecimalDigits.carry (columnSum e K) K=1)
    (hep : wordPrefix (columnSum e K) 4=[11,9,0,0])
    (hf : SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9]) :
    (columnSum f K 4=13 ∧ (columnSum f K 5=12 ∨ columnSum f K 5=17)) ∨
    (columnSum f K 4=18 ∧ (columnSum f K 5=2 ∨ columnSum f K 5=7)) := by
  have hpa := (eighteenTailPrior% prefix_six_of_four) (columnSum a L) 8 6 0 3 ha.2.2.2.2.2.2.1
  have hpb := (eighteenTailPrior% prefix_six_of_four) (columnSum b L) 4 3 0 1 hb.2.2.2.2.2.2.1
  have hpc := (eighteenTailPrior% prefix_six_of_four) (columnSum c L) 2 1 10 0 hc.2.2.2.2.2.2.1
  have hpe := (eighteenTailPrior% prefix_six_of_four) (columnSum e K) 11 9 0 0 hep
  have hpf := (eighteenTailPrior% prefix_six_of_four) (columnSum f K) 5 14 9 9 hf.2.2.2.2.2.2.1
  have hnoa := (eighteenTailPrior% same_step_six_relation) t L d a
    [16,12,0,7] [8,6,0,3] _ _ (by omega) ha hp hpa
  have hnob := (eighteenTailPrior% same_step_six_relation) (t-1) L a b
    [8,6,0,3] [4,3,0,1] _ _ (by omega) hb hpa hpb
  have hnoc := (eighteenTailPrior% same_step_six_relation) (t-1-1) L b c
    [4,3,0,1] [2,1,10,0] _ _ (by omega) hc hpb hpc
  have hcases := three_maps_eighteen
    (columnSum a L 4) (columnSum a L 5)
    (columnSum b L 4) (columnSum b L 5)
    (columnSum c L 4) (columnSum c L 5) hnoa hnob hnoc
  obtain ⟨_ha4,_ha5,_hb4,_hb5,hc4,hc5⟩ := hcases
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
  rw [hc4,hc5] at htail
  have heCases := growing_eight_fourteen
    (columnSum e K 4) (columnSum e K 5) htail
  have hnof := (eighteenTailPrior% same_step_six_relation) (t-1-1-1-1) K e f
    [11,9,0,0] [5,14,9,9] _ _ hK hf hpe hpf
  exact nongrowing_selected_pairs
    (columnSum e K 4) (columnSum e K 5)
    (columnSum f K 4) (columnSum f K 5) heCases.1 heCases.2 hnof

theorem same_chain_eighteen_genuine_sharp
    (t L K : Nat) (d a b c e f : Nat → Nat)
    (hL : 7≤L)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,18])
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
    ((columnSum f K 4=13 ∧ (columnSum f K 5=12 ∨ columnSum f K 5=17)) ∨
     (columnSum f K 4=18 ∧ (columnSum f K 5=2 ∨ columnSum f K 5=7))) ∧
    5≤J ∧ J+1=K ∧ wordPrefix (columnSum q J) 4=[14,18,0,18] ∧
    DecimalDigits.carry (columnSum q J) 5=
      DecimalDigits.carry (columnSum q J) (J-4) ∧
    ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧
        columnSum q J 4=4 ∧ columnSum f K 4=13) ∨
     (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧
        (columnSum q J 4=13 ∨ columnSum q J 4=18) ∧
        columnSum f K 4=columnSum q J 4)) := by
  have hsharp := same_chain_eighteen_sharp t L K d a b c e f
    hL hp ha hb hc he hKL hmap hgrow hep hf
  have hfSelected : columnSum f K 4=13 ∨ columnSum f K 4=18 := by
    rcases hsharp with h13 | h18
    · exact Or.inl h13.1
    · exact Or.inr h18.1
  have hK6 : 6≤K := by omega
  have hports := same_actual_five_fourteen_growing_fifth_ports
    (t-1-1-1-1-1) K J f q hK6 hq hqw hqmap hqgrow
    hf.2.2.2.2.2.2.1 (by omega)
  refine ⟨hsharp,hports.1,hports.2.1,hports.2.2.1,hports.2.2.2.1,?_⟩
  rcases hports.2.2.2.2.1 with ⟨hz,hC4,hC8,hvalue⟩ | ⟨hz,hC13,hC18,hvalue⟩
  · exact Or.inl ⟨hz,by omega,by omega⟩
  · exact Or.inr ⟨hz,by omega,hvalue⟩

def SixteenTwelveEighteenGuardedAncestors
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
    (H=18 →
      (((columnSum f K 4=13 ∧ (columnSum f K 5=12 ∨ columnSum f K 5=17)) ∨
        (columnSum f K 4=18 ∧ (columnSum f K 5=2 ∨ columnSum f K 5=7))) ∧
       (∀ q J,
         Canonical (orbit 196 (t-1-1-1-1-1-1)) q J →
         nextWidth (columnSum q J) J=K →
         (∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i) →
         DecimalDigits.carry (columnSum q J) J=1 →
         5≤J ∧ J+1=K ∧ wordPrefix (columnSum q J) 4=[14,18,0,18] ∧
         DecimalDigits.carry (columnSum q J) 5=
           DecimalDigits.carry (columnSum q J) (J-4) ∧
         ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧
             columnSum q J 4=4 ∧ columnSum f K 4=13) ∨
          (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧
             (columnSum q J 4=13 ∨ columnSum q J 4=18) ∧
             columnSum f K 4=columnSum q J 4)))))

theorem refine_sixteen_twelve_eighteen_guarded
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveHighSixthGrowingFifthPortAncestors t L H d) :
    SixteenTwelveEighteenGuardedAncestors t L H d := by
  have hcopy := old
  obtain ⟨previousGrowing,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,
    htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,
    hftail,hgenuine,hports⟩ := hcopy
  have hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,H] := previous.2.2.1
  refine ⟨old,previousGrowing,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,
    htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,
    hftail,hgenuine,hports,?_⟩
  intro hH18
  rw [hH18] at hp
  have hsharp := same_chain_eighteen_sharp t L K d a b c e f
    hL7 hp ha hb hc he hKL hmap hgrow hep hf
  refine ⟨hsharp,?_⟩
  intro q J hq hqw hqmap hqgrow
  exact (same_chain_eighteen_genuine_sharp t L K d a b c e f
    hL7 hp ha hb hc he hKL hmap hgrow hep hf q J hq hqw hqmap hqgrow).2

def HighFourthEighteenGuardedHistory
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
    SixteenTwelveEighteenGuardedAncestors ((t-1)-1) J (F+10) e

theorem refine_high_fourth_eighteen_guarded
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthUpperFifthGrowingFifthPortHistory t L b p d) :
    HighFourthEighteenGuardedHistory t L b p d := by
  have hcopy := old
  obtain ⟨previousGrowing,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,
    hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,hgenuine,hports⟩ := hcopy
  have hnew := refine_sixteen_twelve_eighteen_guarded ((t-1)-1) J (F+10) e hports
  exact ⟨old,previousGrowing,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,
    hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,hgenuine,hports,hnew⟩

theorem actual_fifteen_zero_seven_high_fourth_eighteen_guarded
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthEighteenGuardedHistory t L b p d := by
  have old := actual_fifteen_zero_seven_high_fourth_growing_fifth_ports
    t L b p d hL hb hpbit hd hp
  exact refine_high_fourth_eighteen_guarded t L b p d old

end Actual196HighFourthEighteenSharp

#print axioms Actual196HighFourthEighteenSharp.same_chain_eighteen_sharp
#print axioms Actual196HighFourthEighteenSharp.same_chain_eighteen_genuine_sharp
#print axioms Actual196HighFourthEighteenSharp.refine_sixteen_twelve_eighteen_guarded
#print axioms Actual196HighFourthEighteenSharp.refine_high_fourth_eighteen_guarded
#print axioms Actual196HighFourthEighteenSharp.actual_fifteen_zero_seven_high_fourth_eighteen_guarded
