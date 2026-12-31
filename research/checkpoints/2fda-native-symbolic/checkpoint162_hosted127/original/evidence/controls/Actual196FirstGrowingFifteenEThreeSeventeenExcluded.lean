import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded

/-!
The SAME complete original high-terminal history excludes I9=17.
The incoming relation retains both Q9=8 and Q9=17; each forces I10>=16.
The existing range lemma and shared original successor obstruction are reused.
No I18 or other original-branch exclusion is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeSeventeenExcluded
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenTenAncestor
open Actual196FirstGrowingFifteenEThreeTenTenSeventeenExcluded
open Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "zeroZeroSeventeenRange%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded
    (`Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded ++ n.getId)))

private theorem incoming_seventeen_tenth_lower
    (K S L : Nat) (q j I : Nat → Nat)
    (a b c d e f g h : Nat)
    (incoming : FifteenTwoGrowingFrame K S L q j I a b c d e f g h)
    (hK : 10<K)
    (hj8 : j 8=8) (hjl8 : DecimalDigits.carry j 8=1)
    (hj9 : j 9=9) (hjb9 : DecimalDigits.carry j (S-9)=0)
    (hrelation : q 9+1=9+9*DecimalDigits.carry q (K-9)) :
    16≤I 10 := by
  have hKS := incoming.width_qj
  have hSL := incoming.width_ji
  have hqb9 := (eThreeFolded% port_bit) q K 9 incoming.q_admissible
  have hq9 : q 9=8 ∨ q 9=17 := by
    rcases (show DecimalDigits.carry q (K-9)=0 ∨
      DecimalDigits.carry q (K-9)=1 by omega) with hb0 | hb1 <;> omega
  have hqb10 := (eThreeFolded% port_bit) q K 10 incoming.q_admissible
  have hdelay : 7≤SevenColumn.lowDigit (q 9) (DecimalDigits.carry q (K-10)) := by
    rcases hq9 with h8 | h17
    · rw [h8]
      unfold SevenColumn.lowDigit
      omega
    · rw [h17]
      unfold SevenColumn.lowDigit
      omega
  have hQJ10 := (eThreeFolded% growing_emission)
    q K 10 incoming.q_admissible hK (by decide) incoming.grow_q
  simp only [Nat.reduceSub] at hQJ10
  rw [incoming.map_qj 10 (by omega)] at hQJ10
  have hj10lower : 7≤j 10 := by omega
  have hJr9 := (eThreeFolded% reverse_frame) j S 9
    incoming.j_admissible (by omega)
  simp only [Nat.reduceAdd] at hJr9
  rw [hj9,hjb9] at hJr9
  have hjb10 : DecimalDigits.carry j (S-10)=0 := by
    unfold SevenColumn.carry at hJr9
    omega
  have hJr10 := (eThreeFolded% reverse_frame) j S 10
    incoming.j_admissible (by omega)
  simp only [Nat.reduceAdd] at hJr10
  rw [hjb10] at hJr10
  have hj10upper : j 10≤9 := by
    unfold SevenColumn.carry at hJr10
    omega
  have hjl9 : DecimalDigits.carry j 9=0 := by
    change (j 8+DecimalDigits.carry j 8)/10=0
    rw [hj8,hjl8]
  have hjl10 : DecimalDigits.carry j 10=0 := by
    change (j 9+DecimalDigits.carry j 9)/10=0
    rw [hj9,hjl9]
  have hJI10 := (eThreeFolded% growing_emission)
    j S 10 incoming.j_admissible (by omega) (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI10
  rw [incoming.map_ji 10 (by omega),hjl10,hj9,hjb10] at hJI10
  have hi10 : I 10=j 10+9 := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.reduceMod,
      Nat.mod_eq_of_lt (by omega : j 10<10)] using hJI10
  omega

theorem incoming_seventeen_terminal_columns
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hR : 11≤R) (hi7 : I 7=10) (hi9 : I 9=17)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hgb8 : DecimalDigits.carry G (L-8)=1) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    16≤I 10 ∧ H 9=16 ∧ G 9=13 ∧ (6≤F 9 ∧ F 9≤7) ∧
      (13≤E 9 ∧ E 9≤16) ∧ C 6=9 ∧ C 7=14 ∧ C 8=8 := by
  have ports := history.previous_ports
  have pair := ports.previous_incoming
  have hRK := history.previous_head.previous_ancestor.width_step
  have hKS := pair.width_qj
  have hSL := pair.width_ji
  have fields :
      j 8=8 ∧ j 9=9 ∧ DecimalDigits.carry j (S-9)=0 ∧
      q 9+1=9+9*DecimalDigits.carry q (K-9) := by
    rcases incoming with first | second
    · rcases first.2.2.2 with h14 | h16 | h17 | h18
      · have hbad := h14.1
        omega
      · have hbad := h16.1
        omega
      · refine ⟨first.1,h17.2.1,h17.2.2,?_⟩
        simpa only [h17.2.1] using first.2.2.1
      · have hbad := h18.1
        omega
    · rcases second.2.2.2.2.2 with h14 | h16
      · have hbad := h14.1
        omega
      · have hbad := h16.1
        omega
  have hi10 := incoming_seventeen_tenth_lower K S L q j I
    a b c d e f g h pair (by omega) fields.1 ports.middle_lower_eight
    fields.2.1 fields.2.2.1 fields.2.2.2
  have sharp := (history.ten_nongrowing hi7).2.2.2 hgb8
  obtain ⟨hh9,hg9,hf9,he9,hc7,hc8⟩ :=
    (zeroZeroSeventeenRange% seventeen_downstream_terminal_range)
      K S L N M V v q j I H G F E A P C a b c d e f g h ports
      (by omega) hi7 sharp.1 hi9 hi10 sharp.2.2.1
      sharp.2.2.2.2.1 hgb8 sharp.2.2.2.2.2
  have hc6 : C 6=9 := by
    simpa only [ports.original_three,Nat.reduceAdd] using ports.previous_remaining.c_six
  exact ⟨history,hi10,hh9,hg9,hf9,he9,hc6,hc7,hc8⟩

theorem actual_original_seventeen_impossible
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=17) : False := by
  have enriched := (refine_ten_terminal_eight_incoming_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,hS,hK,_hagej,_hageq,hSL,hKS,_hnextj,_hnextq,_hmapj,_hmapq,
    _hgrowj,_hgrowq,_frame,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,hR,_hager,hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth,incoming⟩ := enriched.2
  obtain ⟨_savedNinth,_hi8,_hib9,_hh8,_hhb9,hg8,hgb9,_hs6,_lastR⟩ :=
    actual_ten_terminal_eight_next
      t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5
  have base := ports.previous_remaining.previous.previous.1
  have hGr8 := (eThreeFolded% reverse_frame) (columnSum g L) L 8
    base.admissible_G (by omega)
  simp only [Nat.reduceAdd] at hGr8
  rw [hg8,hgb9] at hGr8
  have hgb8 : DecimalDigits.carry (columnSum g L) (L-8)=1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hGr8.symm
  obtain ⟨_savedFrame,_hi10,_hh9,_hg9,_hf9,_he9,hc6,hc7,hc8⟩ :=
    incoming_seventeen_terminal_columns R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n ninth
      (by omega) hi7 hi9 incoming hgb8
  exact Actual196C2BOneFourteenEightTerminalObstruction.actual_fourteen_eight_impossible
    t L N M V K0 W0 v e a p c s history.1.1 history.1.2.1
    ports.previous_remaining.previous.sixth.original_v_zero hc6 hc7 hc8 hs5

theorem refine_original_without_seventeen
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenTenSelectedActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum i L 9≠17 := by
  have selected := (refine_ten_terminal_eight_selected_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  exact ⟨history,selected,fun hi9 =>
    actual_original_seventeen_impossible
      t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9⟩

#print axioms incoming_seventeen_terminal_columns
#print axioms actual_original_seventeen_impossible
#print axioms refine_original_without_seventeen

end Actual196FirstGrowingFifteenEThreeSeventeenExcluded
