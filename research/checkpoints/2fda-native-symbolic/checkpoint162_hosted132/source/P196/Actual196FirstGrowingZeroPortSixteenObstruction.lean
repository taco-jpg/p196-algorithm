import P196.Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction
import P196.Actual196C2BOneJZeroPositiveEarlierActual

/-!
The unselected low-seventh alternative at I6=16 is impossible for the SAME
actual incoming chain. Its two complete growing maps force I7 at least 8.
For v=0, the accepted eighth restriction therefore selects I7=9; the
accepted positive-port/original-successor contradiction removes that whole
I6=16 arm. The complete original records and all selected witnesses remain.

The width-reflection pattern and the common-frame bound J6 <= 12 reuse the
accepted 2d0 source with zero independent arithmetic credit. The two carry
and emission helpers are the already imported seventeenCommonAccepted%
references to accepted cc5d. No inverse enumeration, source replay, earlier
FirstHit premise, or global contradiction is asserted.
-/
namespace Actual196FirstGrowingZeroPortSixteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196C2BOneJZeroPositiveEarlierActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem sixteen_seventh_width
    (i : Nat → Nat) (M : Nat) (hi : Admissible M i) (hM : 8≤M)
    (hp : wordPrefix i 6=[1,3,6,8,13,17]) (h6 : i 6=16) :
    10≤M := by
  have h1 : i 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : i 2=6 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  by_cases hwide : 10≤M
  · exact hwide
  · have hcases : M=8 ∨ M=9 := by omega
    rcases hcases with rfl | rfl
    · have hs := hi.2.2.2.1 1 (by decide)
      change i 1=i 6 at hs
      omega
    · have hs := hi.2.2.2.1 2 (by decide)
      change i 2=i 6 at hs
      omega

private theorem bounded_sixteen_source
    (a x y : Nat) (ha : a≤12) (hx : x<2) (hy : y<2)
    (hout : 16=SevenColumn.lowDigit a 0+SevenColumn.lowDigit 8 x)
    (hcarry : SevenColumn.carry a y=x) : a=8 ∧ x=0 := by
  have height : SevenColumn.lowDigit 8 x=8+x := by
    unfold SevenColumn.lowDigit
    exact Nat.mod_eq_of_lt (by omega)
  have hasmall : a<10 := by
    by_cases h : a<10
    · exact h
    · have hlow : SevenColumn.lowDigit a 0≤2 := by
        unfold SevenColumn.lowDigit
        omega
      omega
  have hbase : SevenColumn.lowDigit a 0=a := by
    simp only [SevenColumn.lowDigit,Nat.add_zero]
    exact Nat.mod_eq_of_lt hasmall
  have hsum : 16=a+8+x := by
    simpa only [hbase,height,Nat.add_assoc] using hout
  have ha8 : a≤8 := by omega
  have hx0 : x=0 := by
    unfold SevenColumn.carry at hcarry
    omega
  exact ⟨by omega,hx0⟩

theorem common_growing_sixteen_seventh_lower_bound
    (q j i : Nat → Nat) (K L M : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqmode : DecimalDigits.carry q K=1)
    (hjmode : DecimalDigits.carry j L=1)
    (hQJ : ∀ k, k<L → nextColumns q K k=j k)
    (hJI : ∀ k, k<M → nextColumns j L k=i k)
    (hpJ : wordPrefix j 6=[10,2,4,4,9,8])
    (hpI : wordPrefix i 6=[1,3,6,8,13,17])
    (hi6 : i 6=16) : 8≤i 7 := by
  have hM10 := sixteen_seventh_width i M hi hM hpI hi6
  have hK8 : 8≤K := by omega
  have hL9 : 9≤L := by omega
  obtain ⟨a,b,c,d,e,hframe⟩ :=
    ten_two_four_four_nine_eight_growing_source q j K L hq (by omega)
      hKL hqmode hQJ hpJ
  have hq5 : q 5=2+9*d :=
    congrArg (fun xs : List Nat => xs.getD 5 0) hframe.source_prefix
  have hj0 : j 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) hpJ
  have hj1 : j 1=2 := congrArg (fun xs : List Nat => xs.getD 1 0) hpJ
  have hj2 : j 2=4 := congrArg (fun xs : List Nat => xs.getD 2 0) hpJ
  have hj3 : j 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hpJ
  have hj4 : j 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hpJ
  have hj5 : j 5=8 := congrArg (fun xs : List Nat => xs.getD 5 0) hpJ
  have hjlo6 : DecimalDigits.carry j 6=0 := by
    simp only [DecimalDigits.carry,hj0,hj1,hj2,hj3,hj4,hj5,
      Nat.reduceAdd,Nat.reduceDiv]
  have hqemit6 := (seventeenCommonAccepted% growing_emission)
    q K 6 hq (by omega) (by decide) hqmode
  change nextColumns q K 6=
    SevenColumn.lowDigit (q 6) (DecimalDigits.carry q 6)+
    SevenColumn.lowDigit (q 5) (DecimalDigits.carry q (K-6)) at hqemit6
  rw [hQJ 6 (by omega),hframe.lower_six,hq5,hframe.reverse_six] at hqemit6
  have hlow : SevenColumn.lowDigit (q 6) d≤9 := by
    unfold SevenColumn.lowDigit
    have hm := Nat.mod_lt (q 6+d) (show 0<10 by decide)
    omega
  have hlast : SevenColumn.lowDigit (2+9*d) e≤3 := by
    have hd := hframe.d_bit
    have he := hframe.e_bit
    have hd01 : d=0 ∨ d=1 := by omega
    rcases hd01 with rfl | rfl <;> unfold SevenColumn.lowDigit <;> omega
  have hjbound : j 6≤12 := by omega
  have hjr6 := DecimalDigits.carry_bounded j L hj.2.2.1 (L-6) (Nat.sub_le L 6)
  have hjr7 := DecimalDigits.carry_bounded j L hj.2.2.1 (L-7) (Nat.sub_le L 7)
  have hjreverse6 := (seventeenCommonAccepted% reverse_frame)
    j L 6 hj (by omega)
  have hjreverse6' :
      SevenColumn.carry (j 6) (DecimalDigits.carry j (L-7))=
        DecimalDigits.carry j (L-6) := by
    simpa only [Nat.reduceAdd] using hjreverse6
  have hJemit6 := (seventeenCommonAccepted% growing_emission)
    j L 6 hj (by omega) (by decide) hjmode
  change nextColumns j L 6=
    SevenColumn.lowDigit (j 6) (DecimalDigits.carry j 6)+
    SevenColumn.lowDigit (j 5) (DecimalDigits.carry j (L-6)) at hJemit6
  rw [hJI 6 (by omega),hi6,hjlo6,hj5] at hJemit6
  obtain ⟨hj6,_hjr6zero⟩ :=
    bounded_sixteen_source (j 6) (DecimalDigits.carry j (L-6))
      (DecimalDigits.carry j (L-7)) hjbound (by omega) (by omega)
      hJemit6 hjreverse6'
  have hJemit7 := (seventeenCommonAccepted% growing_emission)
    j L 7 hj (by omega) (by decide) hjmode
  change nextColumns j L 7=
    SevenColumn.lowDigit (j 7) (DecimalDigits.carry j 7)+
    SevenColumn.lowDigit (j 6) (DecimalDigits.carry j (L-7)) at hJemit7
  rw [hJI 7 (by omega),hj6] at hJemit7
  have hlast : SevenColumn.lowDigit 8 (DecimalDigits.carry j (L-7))=
      8+DecimalDigits.carry j (L-7) := by
    unfold SevenColumn.lowDigit
    exact Nat.mod_eq_of_lt (by omega)
  rw [hlast] at hJemit7
  omega

theorem actual_sixteen_seventh_lower_bound
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) : 8≤columnSum i L 7 := by
  have hunique :=
    actual_one_three_six_eight_thirteen_seventeen_unique_incoming
      t L i (by omega) hi hp
  obtain ⟨j,J,_f,hj,hJ,_hjage,hJL,_hjwidth,hJI,hJmode,_hf,hJp,_hports⟩ :=
    hunique.2
  obtain ⟨q,K,hq,_hK,_hqage,hKJ,_hqwidth,hQJ,hQmode⟩ :=
    actual_ten_two_four_four_nine_eight_growing_predecessor
      (t-1) J j hJ hj hJp
  exact common_growing_sixteen_seventh_lower_bound
    (columnSum q K) (columnSum j J) (columnSum i L) K J L
    (canonical_admissible _ _ _ hq) (canonical_admissible _ _ _ hj)
    (canonical_admissible _ _ _ hi) hL hKJ hJL hQmode hJmode hQJ hJI
    hJp hp h6

theorem first_growing_zero_sixteen_actual_successor_impossible
    (t L N M V K W v : Nat)
    (e a p c s f g h i : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hi : Canonical (orbit 196 ((t-3)-1)) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (eighth : FirstGrowingEighthRestriction L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (hv : v=0) (hi6 : columnSum i L 6=16) : False := by
  have hi7large := actual_sixteen_seventh_lower_bound
    ((t-3)-1) L i eighth.1.width hi hp hi6
  have hi7 : columnSum i L 7=9 := by
    rcases eighth.2 with h15 | h16 | h16one | h17
    · rcases h15 with ⟨_hv,h6,_hlo,_hhi⟩
      omega
    · rcases h16 with ⟨_hv,_h6,h7⟩
      rcases h7 with hlow | hnine
      · omega
      · exact hnine
    · rcases h16one with ⟨h1,_h6,_h7⟩
      omega
    · rcases h17 with ⟨h1,_h6,_h7⟩
      omega
  have positive := first_growing_sixteen_nine_positive_ports
    L N M V v
    (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    eighth.1 hv hi6 hi7
  exact first_growing_positive_actual_fifth_successor_impossible
    t L N M V K W v e a p c s
    (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
    actual positive original

def FirstGrowingZeroPortFifteenHistory
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat) : Prop :=
  FirstGrowingActualEighthHistory t L N M V v e a p c ∧
  OriginalFifthActualSuccessorHistory t K W s ∧ v=0 ∧
  ∃ f g h i,
    SameNongrowingSixStep t L e f
      [18,13,5,4,9,16+v] [9,6,12,11,14,7+v] ∧
    SameNongrowingSixStep (t-1) L f g
      [9,6,12,11,14,7+v] [4,13,5,15,16,13] ∧
    SameNongrowingSixStep (t-2) L g h
      [4,13,5,15,16,13] [2,6,12,17,7,16] ∧
    SameNongrowingSixStep (t-3) L h i
      [2,6,12,17,7,16] [1,3,6,8,13,17] ∧
    FirstGrowingEighthRestriction L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    columnSum i L 6=15

theorem refine_first_growing_zero_port_fifteen
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingActualEighthHistory t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) :
    FirstGrowingZeroPortFifteenHistory t L N M V K W v e a p c s := by
  obtain ⟨f,g,h,i,hEF,hFG,hGH,hHI,hrestriction⟩ := old.2
  have hi6 : columnSum i L 6=15 := by
    rcases hrestriction.2 with h15 | h16 | h16one | h17
    · exact h15.2.1
    · exact False.elim
        (first_growing_zero_sixteen_actual_successor_impossible
          t L N M V K W v e a p c s f g h i old.1 original
          hHI.1 hHI.2.2.2.2.2 hrestriction hv h16.2.1)
    · rcases h16one with ⟨h1,_h6,_h7⟩
      omega
    · rcases h17 with ⟨h1,_h6,_h7⟩
      omega
  exact ⟨old,original,hv,f,g,h,i,hEF,hFG,hGH,hHI,hrestriction,hi6⟩

#print axioms common_growing_sixteen_seventh_lower_bound
#print axioms actual_sixteen_seventh_lower_bound
#print axioms first_growing_zero_sixteen_actual_successor_impossible
#print axioms refine_first_growing_zero_port_fifteen
end Actual196FirstGrowingZeroPortSixteenObstruction
