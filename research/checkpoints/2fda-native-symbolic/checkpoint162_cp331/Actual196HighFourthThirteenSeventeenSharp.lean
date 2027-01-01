import Lean
import P196.Actual196HighFourthSelectedGenuineFifth

/-!
Correlated fifth and sixth columns in the H=13 and H=17 arms of the
retained SAME five-map history. The complete old histories and both
nongrowing alternatives remain. The H=18 arm is unchanged.
The prefix/map transport is credited to the existing fifth-port sources.
No earlier GrowingLow or shifted FirstHitSegment is asserted.
-/
namespace Actual196HighFourthThirteenSeventeenSharp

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
open Actual196HighFourthSelectedGenuineFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SelectedLowerSixthPairs (H A B : Nat) : Prop :=
  (H=13 ∧
    ((A=13 ∧ (B=0 ∨ B=4 ∨ B=12 ∨ B=16)) ∨
     (A=17 ∧ (B=10 ∨ B=14)) ∨
     (A=18 ∧ (B=2 ∨ B=6)))) ∨
  (H=17 ∧
    ((A=13 ∧ (B=0 ∨ B=5 ∨ B=12 ∨ B=17)) ∨
     (A=17 ∧ (B=10 ∨ B=15)) ∨
     (A=18 ∧ (B=2 ∨ B=7))))

def GenuineLowerSixthPairs (H A B C D : Nat) : Prop :=
  (H=13 ∧
    ((A=13 ∧ B=4 ∧
        ((C=4 ∧ D=0) ∨ (C=13 ∧ (D=0 ∨ D=9)))) ∨
     (A=13 ∧ B=12 ∧ (C=4 ∨ C=13) ∧ (D=8 ∨ D=17)) ∨
     (A=17 ∧ B=10 ∧ (C=8 ∨ C=17) ∧ (D=2 ∨ D=11)) ∨
     (A=17 ∧ B=14 ∧ (C=8 ∨ C=17) ∧ (D=6 ∨ D=15)))) ∨
  (H=17 ∧
    ((A=13 ∧ B=5 ∧ (C=4 ∨ C=13) ∧ (D=1 ∨ D=10)) ∨
     (A=13 ∧ B=12 ∧ (C=4 ∨ C=13) ∧ (D=8 ∨ D=17)) ∨
     (A=17 ∧ B=10 ∧ (C=8 ∨ C=17) ∧ (D=2 ∨ D=11)) ∨
     (A=17 ∧ B=15 ∧ (C=8 ∨ C=17) ∧ (D=7 ∨ D=16))))

private theorem nongrowing_first_pair
    (H A B : Nat) (hH : H=13 ∨ H=17)
    (h : NoOverflow [9,H] [A,B] 0 1) :
    (A=9 ∨ A=14) ∧ ((H=13 ∧ B=16) ∨ (H=17 ∧ B=18)) := by
  obtain ⟨z,n,hA,hB,hz,hn,hyA,heA,hyB,heB⟩ :=
    (selectedFifthTailPrior% nongrowing_two_cells) 9 H A B 0 1 h
  have hAcase : A=9 ∨ A=14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyA heA
    omega
  refine ⟨hAcase,?_⟩
  rcases hAcase with rfl | rfl <;>
    rcases hH with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyA heA hyB heB <;>
    omega

private theorem nongrowing_second_pair
    (H A B C D : Nat)
    (hA : A=9 ∨ A=14)
    (hB : (H=13 ∧ B=16) ∨ (H=17 ∧ B=18))
    (h : NoOverflow [A,B] [C,D] 0 1) :
    (H=13 ∧ ((C=9 ∧ D=18) ∨ (C=14 ∧ D=17) ∨ (C=17 ∧ D=7))) ∨
    (H=17 ∧ ((C=14 ∧ D=18) ∨ (C=17 ∧ D=8))) := by
  obtain ⟨z,n,hC,hD,hz,hn,hyC,heC,hyD,heD⟩ :=
    (selectedFifthTailPrior% nongrowing_two_cells) A B C D 0 1 h
  have hCcases : C=9 ∨ C=14 ∨ C=17 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyC heC
    rcases hA with h9 | h14 <;> omega
  rcases hCcases with rfl | rfl | rfl <;>
    rcases hB with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyC heC hyD heD <;>
    omega

private theorem nongrowing_third_pair
    (H C D E F : Nat)
    (hCD :
      (H=13 ∧ ((C=9 ∧ D=18) ∨ (C=14 ∧ D=17) ∨ (C=17 ∧ D=7))) ∨
      (H=17 ∧ ((C=14 ∧ D=18) ∨ (C=17 ∧ D=8))))
    (h : NoOverflow [C,D] [E,F] 0 0) :
    (H=13 ∧ ((E=7 ∧ F=8) ∨ (E=8 ∧ F=13))) ∨
    (H=17 ∧ ((E=7 ∧ F=9) ∨ (E=8 ∧ F=14))) := by
  obtain ⟨z,n,hE,hF,hz,hn,hyE,heE,hyF,heF⟩ :=
    (selectedFifthTailPrior% nongrowing_two_cells) C D E F 0 0 h
  have hEcases : E=4 ∨ E=7 ∨ E=8 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyE heE
    rcases hCD with ⟨hH,hCD⟩ | ⟨hH,hCD⟩ <;> omega
  rcases hEcases with rfl | rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyE heE hyF heF <;>
    rcases hCD with ⟨hH,hCD⟩ | ⟨hH,hCD⟩ <;> omega

private theorem three_maps_lower_pairs
    (H A B C D E F : Nat) (hH : H=13 ∨ H=17)
    (h0 : NoOverflow [16,12,0,7,9,H] [8,6,0,3,A,B] 0 0)
    (h1 : NoOverflow [8,6,0,3,A,B] [4,3,0,1,C,D] 0 0)
    (h2 : NoOverflow [4,3,0,1,C,D] [2,1,10,0,E,F] 0 0) :
    (H=13 ∧ ((E=7 ∧ F=8) ∨ (E=8 ∧ F=13))) ∨
    (H=17 ∧ ((E=7 ∧ F=9) ∨ (E=8 ∧ F=14))) := by
  obtain ⟨z0,hz0,he0,tail0⟩ :=
    (selectedFifthTailPrior% nongrowing_drop_four)
      16 12 0 7 8 6 0 3 [9,H] [A,B] h0
  have hz01 : z0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he0
    omega
  change NoOverflow [9,H] [A,B] 0 z0 at tail0
  rw [hz01] at tail0
  have first := nongrowing_first_pair H A B hH tail0
  obtain ⟨z1,hz1,he1,tail1⟩ :=
    (selectedFifthTailPrior% nongrowing_drop_four)
      8 6 0 3 4 3 0 1 [A,B] [C,D] h1
  have hz11 : z1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he1
    omega
  change NoOverflow [A,B] [C,D] 0 z1 at tail1
  rw [hz11] at tail1
  have second := nongrowing_second_pair H A B C D first.1 first.2 tail1
  obtain ⟨z2,hz2,he2,tail2⟩ :=
    (selectedFifthTailPrior% nongrowing_drop_four)
      4 3 0 1 2 1 10 0 [C,D] [E,F] h2
  have hz20 : z2=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he2
    omega
  change NoOverflow [C,D] [E,F] 0 z2 at tail2
  rw [hz20] at tail2
  exact nongrowing_third_pair H C D E F second tail2

private theorem growing_lower_pairs
    (H E F U V : Nat)
    (hEF :
      (H=13 ∧ ((E=7 ∧ F=8) ∨ (E=8 ∧ F=13))) ∨
      (H=17 ∧ ((E=7 ∧ F=9) ∨ (E=8 ∧ F=14))))
    (h : OverflowTail [1,10,0,E,F] [9,0,0,U,V] 11 1 1) :
    (H=13 ∧ (((U=7 ∨ U=16) ∧ (V=1 ∨ V=10)) ∨
               ((U=8 ∨ U=17) ∧ (V=5 ∨ V=14)))) ∨
    (H=17 ∧ (((U=7 ∨ U=16) ∧ (V=2 ∨ V=11)) ∨
               ((U=8 ∨ U=17) ∧ (V=6 ∨ V=15)))) := by
  obtain ⟨z,hz,he,tail⟩ :=
    (selectedFifthTailPrior% overflow_drop_three)
      1 10 0 9 0 0 11 1 1 [E,F] [U,V] h
  have hz0 : z=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he
    omega
  change OverflowTail [E,F] [U,V] 0 0 z at tail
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
  have hpCases : p=0 ∨ p=1 := by omega
  have hnCases : n=0 ∨ n=1 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  rcases hEF with ⟨rfl,hEF⟩ | ⟨rfl,hEF⟩ <;>
    rcases hEF with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hpCases with rfl | rfl <;>
    rcases hnCases with rfl | rfl <;>
    rcases hrCases with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he0 hy1 he1 hterminal <;>
    omega

private theorem nongrowing_lower_selected_pairs
    (H U V A B : Nat)
    (hUV :
      (H=13 ∧ (((U=7 ∨ U=16) ∧ (V=1 ∨ V=10)) ∨
                 ((U=8 ∨ U=17) ∧ (V=5 ∨ V=14)))) ∨
      (H=17 ∧ (((U=7 ∨ U=16) ∧ (V=2 ∨ V=11)) ∨
                 ((U=8 ∨ U=17) ∧ (V=6 ∨ V=15)))))
    (hAselected : A=13 ∨ A=17 ∨ A=18)
    (h : NoOverflow [11,9,0,0,U,V] [5,14,9,9,A,B] 0 0) :
    SelectedLowerSixthPairs H A B := by
  obtain ⟨z,hz,he,tail⟩ :=
    (selectedFifthTailPrior% nongrowing_drop_four)
      11 9 0 0 5 14 9 9 [U,V] [A,B] h
  have hz1 : z=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at he
    omega
  change NoOverflow [U,V] [A,B] 1 z at tail
  rw [hz1] at tail
  obtain ⟨p,n,hA,hB,hp,hn,hyA,heA,hyB,heB⟩ :=
    (selectedFifthTailPrior% nongrowing_two_cells) U V A B 1 1 tail
  have hpCases : p=0 ∨ p=1 := by omega
  have hnCases : n=0 ∨ n=1 := by omega
  unfold SelectedLowerSixthPairs
  rcases hAselected with rfl | rfl | rfl <;>
    rcases hpCases with rfl | rfl <;>
    rcases hnCases with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyA heA hyB heB <;>
    rcases hUV with ⟨hH,hUV⟩ | ⟨hH,hUV⟩ <;> omega


theorem same_chain_lower_sixth_pairs
    (t L H K : Nat) (d a b c e f : Nat → Nat)
    (hL : 7≤L) (hH : H=13 ∨ H=17)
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
    SelectedLowerSixthPairs H (columnSum f K 4) (columnSum f K 5) := by
  have hselected := same_chain_fifth_selected t L H K d a b c e f
    hL (by omega) hp ha hb hc he hKL hmap hgrow hep hf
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
  have hcases := three_maps_lower_pairs H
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
  have heCases := growing_lower_pairs H
    (columnSum c L 4) (columnSum c L 5)
    (columnSum e K 4) (columnSum e K 5) hcases htail
  have hnof := (selectedFifthTailPrior% same_step_six_relation) (t-1-1-1-1) K e f
    [11,9,0,0] [5,14,9,9] _ _ hK hf hpe hpf
  exact nongrowing_lower_selected_pairs H
    (columnSum e K 4) (columnSum e K 5)
    (columnSum f K 4) (columnSum f K 5) heCases hselected hnof

private theorem genuine_nonnine_low_balance
    (D z n r : Nat) (hD : D<19) (hz : z<2) (hn : n<2) (hr : r<2)
    (hD9 : D≠9) (hreverse : SevenColumn.carry D r=n) :
    SevenColumn.lowDigit D z+10*n=D+z := by
  have hnCases : n=0 ∨ n=1 := by omega
  rcases hnCases with rfl | rfl
  · have hlt : D+z<10 := by
      change (D+r)/10=0 at hreverse
      omega
    rw [show SevenColumn.lowDigit D z=D+z from Nat.mod_eq_of_lt hlt]
    omega
  · have hge : 10≤D+z := by
      change (D+r)/10=1 at hreverse
      omega
    have hlt : D+z<20 := by omega
    change (D+z)%10+10*1=D+z
    omega

private theorem genuine_thirteen_emission
    (B C D z n r : Nat) (hD : D<19) (hn : n<2) (hr : r<2)
    (hports :
      (z=0 ∧ 4≤C ∧ C≤8 ∧ 13=C+9) ∨
      (z=1 ∧ 13≤C ∧ C≤18 ∧ 13=C))
    (hreverse : SevenColumn.carry D r=n)
    (hemit : B=SevenColumn.lowDigit D z+SevenColumn.lowDigit C n) :
    (C=4 ∨ C=13) ∧ 3≤B ∧ B≤14 ∧
    (D+4=B ∨ D=B+5 ∨ (B=3 ∧ C=13 ∧ D=9) ∨
      (B=14 ∧ C=4 ∧ D=9)) ∧
    (B=4 → C=4 → D=0) := by
  have hlowD : SevenColumn.lowDigit D z < 10 := Nat.mod_lt (D+z) (by decide)
  have hcases : (C=4 ∧ z=0) ∨ (C=13 ∧ z=1) := by
    rcases hports with ⟨hz,hlo,hhi,hA⟩ | ⟨hz,hlo,hhi,hA⟩ <;> omega
  have hnCases : n=0 ∨ n=1 := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · by_cases hD9 : D=9
    · rcases hD9 with rfl
      rcases hnCases with rfl | rfl <;>
        simp only [SevenColumn.lowDigit] at hemit <;> omega
    · have hbalance := genuine_nonnine_low_balance D 0 n r hD
        (by decide) hn hr hD9 hreverse
      have hlow : SevenColumn.lowDigit 4 n=4+n :=
        Nat.mod_eq_of_lt (by omega)
      rw [hlow] at hemit
      rcases hnCases with rfl | rfl <;> omega
  · by_cases hD9 : D=9
    · rcases hD9 with rfl
      rcases hnCases with rfl | rfl <;>
        simp only [SevenColumn.lowDigit] at hemit <;> omega
    · have hbalance := genuine_nonnine_low_balance D 1 n r hD
        (by decide) hn hr hD9 hreverse
      have hlow : SevenColumn.lowDigit 13 n=3+n := by
        change (13+n)%10=3+n
        omega
      rw [hlow] at hemit
      rcases hnCases with rfl | rfl <;> omega

private theorem genuine_seventeen_emission
    (B C D z n r : Nat) (hD : D<19) (hn : n<2) (hr : r<2)
    (hports :
      (z=0 ∧ 4≤C ∧ C≤8 ∧ 17=C+9) ∨
      (z=1 ∧ 13≤C ∧ C≤18 ∧ 17=C))
    (hreverse : SevenColumn.carry D r=n)
    (hemit : B=SevenColumn.lowDigit D z+SevenColumn.lowDigit C n) :
    (C=8 ∨ C=17) ∧ 7≤B ∧ B≤18 ∧
    (D+8=B ∨ D=B+1 ∨ (B=7 ∧ C=17 ∧ D=9) ∨
      (B=18 ∧ C=8 ∧ D=9)) := by
  have hlowD : SevenColumn.lowDigit D z < 10 := Nat.mod_lt (D+z) (by decide)
  have hcases : (C=8 ∧ z=0) ∨ (C=17 ∧ z=1) := by
    rcases hports with ⟨hz,hlo,hhi,hA⟩ | ⟨hz,hlo,hhi,hA⟩ <;> omega
  have hnCases : n=0 ∨ n=1 := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · by_cases hD9 : D=9
    · rcases hD9 with rfl
      rcases hnCases with rfl | rfl <;>
        simp only [SevenColumn.lowDigit] at hemit <;> omega
    · have hbalance := genuine_nonnine_low_balance D 0 n r hD
        (by decide) hn hr hD9 hreverse
      have hlow : SevenColumn.lowDigit 8 n=8+n :=
        Nat.mod_eq_of_lt (by omega)
      rw [hlow] at hemit
      rcases hnCases with rfl | rfl <;> omega
  · by_cases hD9 : D=9
    · rcases hD9 with rfl
      rcases hnCases with rfl | rfl <;>
        simp only [SevenColumn.lowDigit] at hemit <;> omega
    · have hbalance := genuine_nonnine_low_balance D 1 n r hD
        (by decide) hn hr hD9 hreverse
      have hlow : SevenColumn.lowDigit 17 n=7+n := by
        change (17+n)%10=7+n
        omega
      rw [hlow] at hemit
      rcases hnCases with rfl | rfl <;> omega

private theorem genuine_eighteen_small_emission_false
    (B C D z n : Nat) (hn : n<2) (hB : B≤7)
    (hports :
      (z=0 ∧ 4≤C ∧ C≤8 ∧ 18=C+9) ∨
      (z=1 ∧ 13≤C ∧ C≤18 ∧ 18=C))
    (hemit : B=SevenColumn.lowDigit D z+SevenColumn.lowDigit C n) : False := by
  have hC : C=18 := by
    rcases hports with ⟨hz,hlo,hhi,hA⟩ | ⟨hz,hlo,hhi,hA⟩ <;> omega
  have hlow : SevenColumn.lowDigit C n=8+n := by
    rw [hC]
    change (18+n)%10=8+n
    omega
  rw [hlow] at hemit
  omega

private theorem genuine_lower_sixth_scalar
    (H A B C D z n r : Nat)
    (hselected : SelectedLowerSixthPairs H A B)
    (hC : C<19) (hD : D<19) (hz : z<2) (hn : n<2) (hr : r<2)
    (hports :
      (z=0 ∧ 4≤C ∧ C≤8 ∧ A=C+9) ∨
      (z=1 ∧ 13≤C ∧ C≤18 ∧ A=C))
    (hreverse4 : SevenColumn.carry C n=z)
    (hreverse5 : SevenColumn.carry D r=n)
    (hemit : B=SevenColumn.lowDigit D z+SevenColumn.lowDigit C n) :
    GenuineLowerSixthPairs H A B C D := by
  have _bounds : C<19 ∧ D<19 ∧ z<2 ∧ n<2 ∧ r<2 := ⟨hC,hD,hz,hn,hr⟩
  have _reverse4 := hreverse4
  unfold SelectedLowerSixthPairs at hselected
  rcases hselected with ⟨rfl,hselected⟩ | ⟨rfl,hselected⟩
  · rcases hselected with ⟨rfl,hB⟩ | ⟨rfl,hB⟩ | ⟨rfl,hB⟩
    · obtain ⟨hCcases,hBmin,hBmax,hrelation,hfour⟩ :=
        genuine_thirteen_emission B C D z n r hD hn hr hports hreverse5 hemit
      rcases hB with hzero | hfourB | htwelve | hsixteen
      · exact False.elim (by omega)
      · have hpair : (C=4 ∧ D=0) ∨ (C=13 ∧ (D=0 ∨ D=9)) := by omega
        exact Or.inl ⟨rfl,Or.inl ⟨rfl,hfourB,hpair⟩⟩
      · have hDcases : D=8 ∨ D=17 := by omega
        exact Or.inl ⟨rfl,Or.inr (Or.inl ⟨rfl,htwelve,hCcases,hDcases⟩)⟩
      · exact False.elim (by omega)
    · obtain ⟨hCcases,hBmin,hBmax,hrelation⟩ :=
        genuine_seventeen_emission B C D z n r hD hn hr hports hreverse5 hemit
      rcases hB with hten | hfourteen
      · have hDcases : D=2 ∨ D=11 := by omega
        exact Or.inl ⟨rfl,Or.inr (Or.inr (Or.inl ⟨rfl,hten,hCcases,hDcases⟩))⟩
      · have hDcases : D=6 ∨ D=15 := by omega
        exact Or.inl ⟨rfl,Or.inr (Or.inr (Or.inr ⟨rfl,hfourteen,hCcases,hDcases⟩))⟩
    · exact False.elim
        (genuine_eighteen_small_emission_false B C D z n hn (by omega) hports hemit)
  · rcases hselected with ⟨rfl,hB⟩ | ⟨rfl,hB⟩ | ⟨rfl,hB⟩
    · obtain ⟨hCcases,hBmin,hBmax,hrelation,hfour⟩ :=
        genuine_thirteen_emission B C D z n r hD hn hr hports hreverse5 hemit
      rcases hB with hzero | hfive | htwelve | hseventeen
      · exact False.elim (by omega)
      · have hDcases : D=1 ∨ D=10 := by omega
        exact Or.inr ⟨rfl,Or.inl ⟨rfl,hfive,hCcases,hDcases⟩⟩
      · have hDcases : D=8 ∨ D=17 := by omega
        exact Or.inr ⟨rfl,Or.inr (Or.inl ⟨rfl,htwelve,hCcases,hDcases⟩)⟩
      · exact False.elim (by omega)
    · obtain ⟨hCcases,hBmin,hBmax,hrelation⟩ :=
        genuine_seventeen_emission B C D z n r hD hn hr hports hreverse5 hemit
      rcases hB with hten | hfifteen
      · have hDcases : D=2 ∨ D=11 := by omega
        exact Or.inr ⟨rfl,Or.inr (Or.inr (Or.inl ⟨rfl,hten,hCcases,hDcases⟩))⟩
      · have hDcases : D=7 ∨ D=16 := by omega
        exact Or.inr ⟨rfl,Or.inr (Or.inr (Or.inr ⟨rfl,hfifteen,hCcases,hDcases⟩))⟩
    · exact False.elim
        (genuine_eighteen_small_emission_false B C D z n hn (by omega) hports hemit)

def GenuineLowerSixthPorts (H K J : Nat) (f q : Nat → Nat) : Prop :=
  6≤J ∧ J+1=K ∧ wordPrefix (columnSum q J) 4=[14,18,0,18] ∧
  DecimalDigits.carry (columnSum q J) 5=
    DecimalDigits.carry (columnSum q J) (J-4) ∧
  DecimalDigits.carry (columnSum q J) (J-4)<2 ∧
  DecimalDigits.carry (columnSum q J) (J-5)<2 ∧
  DecimalDigits.carry (columnSum q J) (J-6)<2 ∧
  SevenColumn.carry (columnSum q J 4)
    (DecimalDigits.carry (columnSum q J) (J-5))=
    DecimalDigits.carry (columnSum q J) (J-4) ∧
  SevenColumn.carry (columnSum q J 5)
    (DecimalDigits.carry (columnSum q J) (J-6))=
    DecimalDigits.carry (columnSum q J) (J-5) ∧
  columnSum f K 5=
    SevenColumn.lowDigit (columnSum q J 5)
      (DecimalDigits.carry (columnSum q J) (J-4))+
    SevenColumn.lowDigit (columnSum q J 4)
      (DecimalDigits.carry (columnSum q J) (J-5)) ∧
  (columnSum f K 4=13 ∨ columnSum f K 4=17) ∧
  GenuineLowerSixthPairs H (columnSum f K 4) (columnSum f K 5)
    (columnSum q J 4) (columnSum q J 5)

theorem same_actual_lower_sixth_growing
    (t K J H : Nat) (f q : Nat → Nat)
    (hK : 6≤K)
    (hselected : SelectedLowerSixthPairs H (columnSum f K 4) (columnSum f K 5))
    (hq : Canonical (orbit 196 (t-1)) q J)
    (hqw : nextWidth (columnSum q J) J=K)
    (hqmap : ∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i)
    (hqgrow : DecimalDigits.carry (columnSum q J) J=1)
    (hfp : wordPrefix (columnSum f K) 4=[5,14,9,9]) :
    GenuineLowerSixthPorts H K J f q := by
  have hAselected : columnSum f K 4=13 ∨ columnSum f K 4=17 ∨ columnSum f K 4=18 := by
    rcases hselected with ⟨_hH,hpairs⟩ | ⟨_hH,hpairs⟩ <;> omega
  have hports := same_actual_five_fourteen_growing_fifth_ports
    t K J f q hK hq hqw hqmap hqgrow hfp (by omega)
  let Q := columnSum q J
  have ha : Admissible J Q := canonical_admissible _ _ _ hq
  have hprefix : wordPrefix Q 4=[14,18,0,18] := hports.2.2.1
  have hQ0 : Q 0=14 := congrArg (fun xs : List Nat => xs.headD 0) hprefix
  have hJ6 : 6≤J := by
    have hJ5 := hports.1
    by_cases hsmall : J=5
    · have hsym := ha.2.2.2.1 0 (by omega)
      have hindex : J-1-0=4 := by omega
      rw [hindex] at hsym
      have hQ4 : Q 4=14 := hsym.symm.trans hQ0
      have hcases := hports.2.2.2.2.1
      change
        (DecimalDigits.carry Q (J-4)=0 ∧ 4≤Q 4 ∧ Q 4≤8 ∧
          columnSum f K 4=Q 4+9) ∨
        (DecimalDigits.carry Q (J-4)=1 ∧ 13≤Q 4 ∧ Q 4≤18 ∧
          columnSum f K 4=Q 4) at hcases
      rcases hcases with ⟨hz,hC4,hC8,hvalue⟩ | ⟨hz,hC13,hC18,hvalue⟩ <;> omega
    · omega
  have hC : Q 4<19 := by
    have hb := ha.2.2.1 4 (by omega)
    omega
  have hD : Q 5<19 := by
    have hb := ha.2.2.1 5 (by omega)
    omega
  have hz : DecimalDigits.carry Q (J-4)<2 := by
    have hb := DecimalDigits.carry_bounded Q J ha.2.2.1 (J-4) (by omega)
    omega
  have hn : DecimalDigits.carry Q (J-5)<2 := by
    have hb := DecimalDigits.carry_bounded Q J ha.2.2.1 (J-5) (by omega)
    omega
  have hr : DecimalDigits.carry Q (J-6)<2 := by
    have hb := DecimalDigits.carry_bounded Q J ha.2.2.1 (J-6) (by omega)
    omega
  have hindex4 : J-1-4=J-5 := by omega
  have hindex5 : J-1-5=J-6 := by omega
  have hreverse4 :
      SevenColumn.carry (Q 4) (DecimalDigits.carry Q (J-5))=
        DecimalDigits.carry Q (J-4) := by
    have href := (folded_carry_transition Q J 4 (by omega) ha.2.2.2.1).2
    simpa only [hindex4] using href.symm
  have hreverse5 :
      SevenColumn.carry (Q 5) (DecimalDigits.carry Q (J-6))=
        DecimalDigits.carry Q (J-5) := by
    have href := (folded_carry_transition Q J 5 (by omega) ha.2.2.2.1).2
    simpa only [hindex5] using href.symm
  have hlower5 : DecimalDigits.carry Q 5=DecimalDigits.carry Q (J-4) :=
    hports.2.2.2.1
  have hsym : Q (J-5)=Q 4 := by
    have hh := ha.2.2.2.1 4 (by omega)
    simpa only [hindex4] using hh.symm
  have hemit := folded_emission_overflow Q J 5 (by omega) hqgrow
  have hpoint : nextColumns Q J 5=columnSum f K 5 := hqmap 5 (by omega)
  have hout : columnSum f K 5=
      SevenColumn.lowDigit (Q 5) (DecimalDigits.carry Q (J-4))+
      SevenColumn.lowDigit (Q 4) (DecimalDigits.carry Q (J-5)) := by
    rw [hpoint] at hemit
    simpa only [extended,show 5<J from by omega,
      show J-5<J from by omega,if_true,output,
      hlower5,hsym,SevenColumn.lowDigit] using hemit
  have hpairs := genuine_lower_sixth_scalar H
    (columnSum f K 4) (columnSum f K 5) (Q 4) (Q 5)
    (DecimalDigits.carry Q (J-4)) (DecimalDigits.carry Q (J-5))
    (DecimalDigits.carry Q (J-6)) hselected hC hD hz hn hr
    hports.2.2.2.2.1 hreverse4 hreverse5 hout
  have hA : columnSum f K 4=13 ∨ columnSum f K 4=17 := by
    rcases hpairs with ⟨_hH,hpairs⟩ | ⟨_hH,hpairs⟩ <;> omega
  exact ⟨hJ6,hports.2.1,hprefix,hlower5,hz,hn,hr,
    hreverse4,hreverse5,hout,hA,hpairs⟩

end Actual196HighFourthThirteenSeventeenSharp

#print axioms Actual196HighFourthThirteenSeventeenSharp.same_chain_lower_sixth_pairs
#print axioms Actual196HighFourthThirteenSeventeenSharp.same_actual_lower_sixth_growing
