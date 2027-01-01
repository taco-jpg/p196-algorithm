import Lean
import P196.Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar
import P196.Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar
import P196.Actual196FirstGrowingOneSixteenTwelveThreeNinthCoupling

/-!
The SAME incoming J-to-I map bounds the next column without another inverse search.
The source-nine reverse guards are supplied by the existing Incoming theorem.
The outgoing maps then exclude two unit reverse carries and three zero reverse carries.
The retained Eleven scalar is imported, not copied or re-evaluated.
-/
namespace Actual196FirstGrowingOneSixteenTwelveThreeHighNinthCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonSourceHeadEighteenActualHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenTwelveScalar
open Actual196FirstGrowingOneSixteenTwelveCoupling
open Actual196FirstGrowingSixteenTwelveThreeIncoming
open Actual196FirstGrowingOneSixteenTwelveThreeNinthScalar
open Actual196FirstGrowingOneSixteenTwelveThreeNinthCoupling
open Actual196FirstGrowingOneSixteenTwelveThreeElevenNinthScalar
open Actual196FirstGrowingOneSixteenTwelveThreeHighNinthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem twelve_three_same_incoming_tenth_bounds
    (r q j i : Nat → Nat) (R K L M c d x y z v w n : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqmode : DecimalDigits.carry q K=1)
    (hjmode : DecimalDigits.carry j L=1)
    (hQJ : ∀ k, k<L → nextColumns q K k=j k)
    (hJI : ∀ k, k<M → nextColumns j L k=i k)
    (hpJ : wordPrefix j 6=[10,2,4,4,9,8])
    (hpI : wordPrefix i 6=[1,3,6,8,13,17])
    (hi6 : i 6=16) (hi7 : i 7=12) (hi8 : i 8=3)
    (hhead : HeadEighteenGrowingFrame R K c d r q x y z v w n)
    (hi9 : 10≤i 9) :
    12≤M ∧ i 9≤i 10+10 ∧ i 10≤i 9 := by
  obtain ⟨hj8,hjlo9,_hjr8,hjr9,_hir9⟩ :=
    twelve_three_same_incoming_ports r q j i R K L M c d x y z v w n
      hq hj hi hM hKL hLM hqmode hjmode hQJ hJI hpJ hpI hi6 hi7 hi8 hhead
  have hM10 := (oneSixteenZeroPrior% sixteen_seventh_width) i M hi hM hpI hi6
  have hi0 : i 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hpI
  have hi1 : i 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) hpI
  have hM12 : 12≤M := by
    by_cases hwide : 12≤M
    · exact hwide
    · have hcases : M=10 ∨ M=11 := by omega
      rcases hcases with h10 | h11
      · have href := hi.2.2.2.1 0 (by omega)
        rw [h10] at href
        change i 0=i 9 at href
        omega
      · have href := hi.2.2.2.1 1 (by omega)
        rw [h11] at href
        change i 1=i 9 at href
        omega
  have hL11 : 11≤L := by omega
  have hreverse9 := (seventeenCommonAccepted% reverse_frame)
    j L 9 hj (by omega)
  simp only [Nat.reduceAdd,hjr9] at hreverse9
  have hj9bound : j 9≤9 := by
    unfold SevenColumn.carry at hreverse9
    omega
  have heJ9 := (seventeenCommonAccepted% growing_emission)
    j L 9 hj (by omega) (by decide) hjmode
  change nextColumns j L 9=
    SevenColumn.lowDigit (j 9) (DecimalDigits.carry j 9)+
    SevenColumn.lowDigit (j 8) (DecimalDigits.carry j (L-9)) at heJ9
  rw [hJI 9 (by omega),hjlo9,hj8,hjr9] at heJ9
  have hJI9 : i 9=SevenColumn.lowDigit (j 9) 1+9 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod] using heJ9
  have hj9ne : j 9≠9 := by
    intro h9
    have he : i 9=9 := by
      simpa only [h9,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hJI9
    omega
  have hj9small : j 9+1<10 := by omega
  have hI9 : i 9=j 9+10 := by
    have he := hJI9
    simp only [SevenColumn.lowDigit,Nat.mod_eq_of_lt hj9small] at he
    omega
  have hjlo10 : DecimalDigits.carry j 10=0 := by
    change (j 9+DecimalDigits.carry j 9)/10=0
    rw [hjlo9]
    omega
  have hjr10 : DecimalDigits.carry j (L-10)<2 := by
    have hb := DecimalDigits.carry_bounded j L hj.2.2.1 (L-10) (Nat.sub_le L 10)
    omega
  have heJ10 := (seventeenCommonAccepted% growing_emission)
    j L 10 hj (by omega) (by decide) hjmode
  change nextColumns j L 10=
    SevenColumn.lowDigit (j 10) (DecimalDigits.carry j 10)+
    SevenColumn.lowDigit (j 9) (DecimalDigits.carry j (L-10)) at heJ10
  rw [hJI 10 (by omega),hjlo10] at heJ10
  have hlastsmall : j 9+DecimalDigits.carry j (L-10)<10 := by omega
  have hlast : SevenColumn.lowDigit (j 9) (DecimalDigits.carry j (L-10))=
      j 9+DecimalDigits.carry j (L-10) := by
    exact Nat.mod_eq_of_lt hlastsmall
  have hfirst : SevenColumn.lowDigit (j 10) 0<10 := Nat.mod_lt _ (by decide)
  rw [hlast] at heJ10
  exact ⟨hM12,by omega,by omega⟩

theorem twelve_three_same_outgoing_tenth_reverse_guards
    (L N M V : Nat) (I H G F E A P C : Nat → Nat)
    (input : FirstGrowingEighthFrame L N M V 1 I H G F E A P C)
    (hL : 11≤L) (hi8 : I 8=3) (hi9 : 11≤I 9) (hi9upper : I 9≤13)
    (hH8 : H 8=8) (hi10lower : 2≤I 10) (hi10upper : I 10≤I 9) :
    (DecimalDigits.carry I (L-10)=0 ∨ DecimalDigits.carry H (L-10)=0) ∧
    (DecimalDigits.carry I (L-10)=0 →
      DecimalDigits.carry H (L-10)=0 →
      DecimalDigits.carry G (L-10)=1) := by
  have loI9 : DecimalDigits.carry I 9=0 := by
    change (I 8+DecimalDigits.carry I 8)/10=0
    rw [hi8]
    have hb := DecimalDigits.carry_bounded I L input.admissible_I.2.2.1 8 (by omega)
    omega
  have loI10 : DecimalDigits.carry I 10=1 := by
    change (I 9+DecimalDigits.carry I 9)/10=1
    rw [loI9]
    omega
  have loH9 : DecimalDigits.carry H 9=0 := by
    change (H 8+DecimalDigits.carry H 8)/10=0
    rw [hH8]
    have hb := DecimalDigits.carry_bounded H L input.admissible_H.2.2.1 8 (by omega)
    omega
  have bitI10 := (oneTwelveCouplingPrior% back_bit) I L 10 input.admissible_I
  have bitH10 := (oneTwelveCouplingPrior% back_bit) H L 10 input.admissible_H
  have bitG10 := (oneTwelveCouplingPrior% back_bit) G L 10 input.admissible_G
  have bitI11 := (oneTwelveCouplingPrior% back_bit) I L 11 input.admissible_I
  have bitH11 := (oneTwelveCouplingPrior% back_bit) H L 11 input.admissible_H
  have mapIH9 := (oneTwelveCouplingPrior% nongrowing_cell) L 9 I H
    input.admissible_I (by omega) input.mode_I input.map_IH
  simp only [Nat.reduceAdd] at mapIH9
  rw [loI9] at mapIH9
  have hH9small := eleven_thirteen_lower_zero_output_small
    (I 9) (H 9) (DecimalDigits.carry I (L-10))
    hi9 hi9upper bitI10 mapIH9
  have loH10 : DecimalDigits.carry H 10=0 := by
    change (H 9+DecimalDigits.carry H 9)/10=0
    rw [loH9,Nat.add_zero]
    omega
  have revI10 := (positiveBoundaryAccepted% reverse_frame) I L 10
    input.admissible_I (by omega)
  have revH10 := (positiveBoundaryAccepted% reverse_frame) H L 10
    input.admissible_H (by omega)
  have revG10 := (positiveBoundaryAccepted% reverse_frame) G L 10
    input.admissible_G (by omega)
  simp only [Nat.reduceAdd] at revI10 revH10 revG10
  have mapIH10 := (oneTwelveCouplingPrior% nongrowing_cell) L 10 I H
    input.admissible_I (by omega) input.mode_I input.map_IH
  have mapHG10 := (oneTwelveCouplingPrior% nongrowing_cell) L 10 H G
    input.admissible_H (by omega) input.mode_H input.map_HG
  simp only [Nat.reduceAdd] at mapIH10 mapHG10
  rw [loI10] at mapIH10
  rw [loH10] at mapHG10
  have hnotBoth : DecimalDigits.carry I (L-10)=0 ∨
      DecimalDigits.carry H (L-10)=0 := by
    by_cases hIzero : DecimalDigits.carry I (L-10)=0
    · exact Or.inl hIzero
    · have hIone : DecimalDigits.carry I (L-10)=1 := by omega
      by_cases hHzero : DecimalDigits.carry H (L-10)=0
      · exact Or.inr hHzero
      · have hHone : DecimalDigits.carry H (L-10)=1 := by omega
        have ri := revI10
        have rh := revH10
        rw [hIone] at ri
        rw [hHone] at rh
        have hlarge := two_reverse_ones_force_large_source
          (I 10) (H 10) (DecimalDigits.carry I (L-11))
          (DecimalDigits.carry H (L-11)) bitI11 bitH11 ri rh mapIH10
        omega
  refine ⟨hnotBoth,?_⟩
  intro hIzero hHzero
  by_cases hGzero : DecimalDigits.carry G (L-10)=0
  · have ri := revI10
    have rh := revH10
    have rg := revG10
    rw [hIzero] at ri
    rw [hHzero] at rh
    rw [hGzero] at rg
    have hsmall := three_zero_reverse_tenth_at_most_one
      (I 10) (H 10) (G 10) (DecimalDigits.carry I (L-11))
      (DecimalDigits.carry H (L-11)) (DecimalDigits.carry G (L-11))
      ri rh rg mapIH10 mapHG10
    omega
  · omega

theorem actual_sixteen_twelve_three_tenth_bounds
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) (h7 : columnSum i L 7=12)
    (h8 : columnSum i L 8=3) (h9 : 10≤columnSum i L 9) :
    12≤L ∧ columnSum i L 9≤columnSum i L 10+10 ∧
      columnSum i L 10≤columnSum i L 9 := by
  have hunique :=
    actual_one_three_six_eight_thirteen_seventeen_unique_incoming
      t L i (by omega) hi hp
  obtain ⟨j,J,_f,hj,hJ,_hjage,hJL,_hjwidth,hJI,hJmode,_hf,hJp,_hports⟩ :=
    hunique.2
  obtain ⟨q,K,hq,hK,_hqage,hKJ,_hqwidth,hQJ,hQmode⟩ :=
    actual_ten_two_four_four_nine_eight_growing_predecessor
      (t-1) J j hJ hj hJp
  obtain ⟨a,b,c,d,e,hcommon⟩ :=
    ten_two_four_four_nine_eight_growing_source (columnSum q K) (columnSum j J)
      K J (canonical_admissible _ _ _ hq) hK hKJ hQmode hQJ hJp
  have hhead := actual_common_source_head_eighteen_history
    ((t-1)-1) K a b c d q hcommon.a_bit hcommon.b_bit hcommon.c_bit
      hcommon.d_bit hK hq hcommon.source_prefix
  obtain ⟨_ha,_hb,_hcd,r,R,x,y,z,v,w,n,_hr,_hR,_hrage,_hRK,
    _hrwidth,_hRQ,_hRmode,hrframe,_hguard⟩ := hhead
  exact twelve_three_same_incoming_tenth_bounds
    (columnSum r R) (columnSum q K) (columnSum j J) (columnSum i L)
    R K J L c d x y z v w n
    (canonical_admissible _ _ _ hq) (canonical_admissible _ _ _ hj)
    (canonical_admissible _ _ _ hi) hL hKJ hJL hQmode hJmode hQJ hJI
    hJp hp h6 h7 h8 hrframe h9

end Actual196FirstGrowingOneSixteenTwelveThreeHighNinthCoupling

#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthCoupling.twelve_three_same_incoming_tenth_bounds
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthCoupling.twelve_three_same_outgoing_tenth_reverse_guards
#print axioms Actual196FirstGrowingOneSixteenTwelveThreeHighNinthCoupling.actual_sixteen_twelve_three_tenth_bounds
