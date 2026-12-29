import P196.Actual196FiveFamilyFinalFZeroFirstBlock
import P196.Actual196FiveFamilyFinalFZeroGrowingBalances
import P196.Actual196FiveFamilyFinalFZeroFiveFourEleven

/-!
Two genuine growing predecessors after the SAME four-step F-zero block.
The exceptional head-ten source9 retains lower carry0 and reverse carry1.
Both source-nine fourth-column choices and the two original new bits remain.
-/
namespace Actual196FiveFamilyFinalFZeroHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FiveFamilyFinalFZeroBalances

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FinalFZeroMiddleCases (p q C D : Nat) : Prop :=
  (p = 0 ∧ q = 0 ∧ C = 0 ∧ D = 0) ∨
    (p = 0 ∧ q = 0 ∧ C = 9 ∧ D = 9) ∨
    (p = 1 ∧ q = 1 ∧ C = 18 ∧ D = 0) ∨
    (p = 1 ∧ q = 1 ∧ C = 18 ∧ D = 9)

def FinalFZeroMiddleBlock
    (t L H : Nat) (d e6 : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧
    wordPrefix (columnSum d L) 5 = [1,0,13,7,4] ∧
    ∃ e5 K p q C D,
      K+1 = L ∧ H+1 = K ∧ 7 ≤ H ∧
      p < 2 ∧ q < 2 ∧ q ≤ p ∧ FinalFZeroMiddleCases p q C D ∧
      FinalFZeroStep t L K 1 d e5 ∧
      FinalFZeroStep (t-1) K H 1 e5 e6 ∧
      Canonical (orbit 196 (t-2)) e6 H ∧
      wordPrefix (columnSum e5 K) 5 = [10,9,3,4+9*p,9*q] ∧
      wordPrefix (columnSum e6 H) 5 = [9,9,13,C,D] ∧
      OverflowTail [0,13,7,4] (segment (columnSum e5 K) 1 4) 10 1 1 ∧
      OverflowTail [9,3,4+9*p,9*q] (segment (columnSum e6 H) 1 4) 9 0 1

theorem actual_final_f_zero_middle_block
    (t L E : Nat) (digits : Nat → Nat) (hL : 9 ≤ L)
    (hE : E = 2 ∨ E = 4)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [1,0,13,7,E]) :
    ∃ e6 H, FinalFZeroMiddleBlock t L H digits e6 := by
  have ht := actual_width_four_positive t L digits (by omega) hd
  have hhead := congrArg (fun xs : List Nat => xs.headD 0) hp
  change columnSum digits L 0 = 1 at hhead
  obtain ⟨e5,K,he5,hw5,hmap5,ho5⟩ :=
    actual_head_one_growing_predecessor t L digits ht (by omega) hd hhead
  let q5 := columnSum e5 K
  have ha5 : Admissible K q5 := canonical_admissible _ _ _ he5
  change nextWidth q5 K = L at hw5
  change DecimalDigits.carry q5 K = 1 at ho5
  have hKL : K+1 = L := by simpa [nextWidth,ho5] using hw5
  have hip5 := (Actual196FiveFamilyFinalF.image_five q5 K L digits (by omega) hmap5).trans hp
  obtain ⟨hzero5,htail5⟩ :=
    Actual196FiveFamilyFinalF.growing_five_frame 1 0 13 7 E q5 K ha5 (by omega) ho5 hip5
  change q5 0 = 10 at hzero5
  change OverflowTail [0,13,7,E] (segment q5 1 4) 10 1 1 at htail5
  obtain ⟨hE4,p,q,hpbit,hqbit,hqp,hs5⟩ := growing_final_f_zero_one E hE _ htail5
  have hp5 := Actual196FiveFamilyFinalF.prefix_five_of_tail
    q5 10 9 3 (4+9*p) (9*q) hzero5 hs5
  have step5 : FinalFZeroStep t L K 1 digits e5 := ⟨he5,hw5,hmap5,ho5⟩
  have ht5 := actual_width_four_positive (t-1) K e5 (by omega) he5
  obtain ⟨e6,H,he6,hw6,hmap6⟩ := ZeroGapASecondActual.previous_columns
    (t-1) K e5 ht5 he5
  let q6 := columnSum e6 H
  have ha6 : Admissible H q6 := canonical_admissible _ _ _ he6
  change nextWidth q6 H = K at hw6
  have hmax : nextWidth q6 H ≤ H+1 := by unfold nextWidth; split <;> omega
  have hH : 7 ≤ H := by omega
  have hip6 := (Actual196FiveFamilyFinalF.image_five q6 H K e5 (by omega) hmap6).trans hp5
  have ho6 : DecimalDigits.carry q6 H = 1 := by
    by_cases ho0 : DecimalDigits.carry q6 H = 0
    · have hip3 := Actual196FiveFamilyFinalF.first_three_of_five
        (nextColumns q6 H) 10 9 3 (4+9*p) (9*q) hip6
      have hno := nongrowing_prefix q6 H 3 [10,9,3] ha6 (by omega) ho0 hip3
      have hs := ng_final_f_zero_ten_prefix _ hno
      exact False.elim (Actual196FiveFamilyFinalFZero.actual_five_four_eleven_impossible
        ((t-1)-1) H e6 (by omega) he6 hs)
    · have hb := DecimalDigits.carry_bounded q6 H ha6.2.2.1 H (Nat.le_refl H)
      omega
  have hHK : H+1 = K := by simpa [nextWidth,ho6] using hw6
  obtain ⟨hzero6,htail6⟩ :=
    Actual196FiveFamilyFinalF.growing_five_frame
      10 9 3 (4+9*p) (9*q) q6 H ha6 (by omega) ho6 hip6
  change q6 0 = 9 at hzero6
  change OverflowTail [9,3,4+9*p,9*q] (segment q6 1 4) 9 0 1 at htail6
  have hcases := growing_final_f_zero_ten p q hpbit hqbit hqp _ htail6
  have hex : ∃ C D, FinalFZeroMiddleCases p q C D ∧
      wordPrefix q6 5 = [9,9,13,C,D] := by
    rcases hcases with ⟨hp0,hq0,hs⟩ | ⟨hp0,hq0,hs⟩ |
      ⟨hp1,hq1,hs⟩ | ⟨hp1,hq1,hs⟩
    · exact ⟨0,0,Or.inl ⟨hp0,hq0,rfl,rfl⟩,
        Actual196FiveFamilyFinalF.prefix_five_of_tail q6 9 9 13 0 0 hzero6 hs⟩
    · exact ⟨9,9,Or.inr (Or.inl ⟨hp0,hq0,rfl,rfl⟩),
        Actual196FiveFamilyFinalF.prefix_five_of_tail q6 9 9 13 9 9 hzero6 hs⟩
    · exact ⟨18,0,Or.inr (Or.inr (Or.inl ⟨hp1,hq1,rfl,rfl⟩)),
        Actual196FiveFamilyFinalF.prefix_five_of_tail q6 9 9 13 18 0 hzero6 hs⟩
    · exact ⟨18,9,Or.inr (Or.inr (Or.inr ⟨hp1,hq1,rfl,rfl⟩)),
        Actual196FiveFamilyFinalF.prefix_five_of_tail q6 9 9 13 18 9 hzero6 hs⟩
  obtain ⟨C,D,hcases6,hp6⟩ := hex
  have step6 : FinalFZeroStep (t-1) K H 1 e5 e6 := ⟨he6,hw6,hmap6,ho6⟩
  have he6' : Canonical (orbit 196 (t-2)) e6 H := by
    simpa only [Nat.sub_sub] using he6
  have hp4 : wordPrefix (columnSum digits L) 5 = [1,0,13,7,4] := by
    simpa only [hE4] using hp
  have htail5' : OverflowTail [0,13,7,4] (segment q5 1 4) 10 1 1 := by
    simpa only [hE4] using htail5
  exact ⟨e6,H,hd,hp4,e5,K,p,q,C,D,hKL,hHK,hH,hpbit,hqbit,hqp,hcases6,
    step5,step6,he6',hp5,hp6,htail5',htail6⟩

end Actual196FiveFamilyFinalFZeroHistory

#print axioms Actual196FiveFamilyFinalFZeroHistory.actual_final_f_zero_middle_block
