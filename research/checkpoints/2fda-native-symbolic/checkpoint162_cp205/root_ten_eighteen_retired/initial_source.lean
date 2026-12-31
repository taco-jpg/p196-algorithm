import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEightIncoming
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
The I9=18 alternative in the original terminal-eight history has a
genuine neutral-nine boundary in the SAME J -> I growing map.
The accepted whole-word tail theorem removes Ireverse10=1.
The original history remains; no global contradiction is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenBoundary

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ten_eighteen_boundary_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hi9 : I 9=18) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    j 8=8 ∧ j 9=9 ∧ DecimalDigits.carry j 10=0 ∧
    DecimalDigits.carry j (S-10)=1 ∧
    DecimalDigits.carry I (L-10)=0 ∧ I 10≤9 ∧ H 9=17 ∧
    G 9=14+DecimalDigits.carry H (L-10) := by
  have old := history.previous_ports.previous_incoming
  have base := history.previous_ports.previous_remaining.previous.previous.1
  have hselected : j 8=8 ∧ j 9=9 ∧ DecimalDigits.carry j (S-9)=1 := by
    rcases incoming with hsmall | hhigh
    · obtain ⟨hj8,_hq8,_hrelation,hiCases⟩ := hsmall
      rcases hiCases with h14 | h16 | h17 | h18 <;> omega
    · rcases hhigh.2.2.2.2.2 with h14 | h16 <;> omega
  obtain ⟨hj8,hj9,hjr9⟩ := hselected
  have h9S : 9<S := by
    have hR := history.ancestor_width
    have hRK := history.previous_head.previous_ancestor.width_step
    have hKS := old.width_qj
    omega
  have h10L : 10<L := by
    have hSL := old.width_ji
    omega
  have hjl9 : DecimalDigits.carry j 9=0 := by
    have hbit := DecimalDigits.carry_bounded j S old.j_admissible.2.2.1 8 (by omega)
    change (j 8+DecimalDigits.carry j 8)/10=0
    rw [hj8]
    omega
  have hjl10 : DecimalDigits.carry j 10=0 := by
    change (j 9+DecimalDigits.carry j 9)/10=0
    rw [hj9,hjl9]
  have hjrev := (eThreeNinthFolded% reverse_frame) j S 9 old.j_admissible h9S
  simp only [Nat.reduceAdd] at hjrev
  rw [hjr9,hj9] at hjrev
  have hjr10 : DecimalDigits.carry j (S-10)=1 := by
    have hbit := (eThreeNinthFolded% port_bit) j S 10 old.j_admissible
    unfold SevenColumn.carry at hjrev
    omega
  have hir10 :=
    P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
      j I S L 9 old.j_admissible base.admissible_I old.width_ji.symm
      h9S old.grow_j old.map_ji hj9 hjl10 hjr10
  have hirNext := (eThreeNinthFolded% reverse_frame) I L 10
    base.admissible_I h10L
  simp only [Nat.reduceAdd] at hirNext
  rw [hir10] at hirNext
  have hi10 : I 10≤9 := by
    unfold SevenColumn.carry at hirNext
    omega
  have hi8 : I 8=11 := by
    have hnext := history.ten_ninth hi7
    rcases hnext.2.2 with hsmall | hhigh <;> omega
  have hil9 : DecimalDigits.carry I 9=1 := by
    have hbit := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 8 (by omega)
    change (I 8+DecimalDigits.carry I 8)/10=1
    rw [hi8]
    omega
  have hIr := (eThreeNinthFolded% reverse_frame) I L 9
    base.admissible_I (by omega)
  simp only [Nat.reduceAdd] at hIr
  rw [hi9,hir10] at hIr
  have hir9 : DecimalDigits.carry I (L-9)=1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hIr
  have hh8 : H 8=4 := by
    have hnext := history.ten_nongrowing hi7
    rcases hnext.2.2.1 with h9 | h10 | h11 <;> omega
  have hhl9 : DecimalDigits.carry H 9=0 := by
    have hbit := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 8 (by omega)
    change (H 8+DecimalDigits.carry H 8)/10=0
    rw [hh8]
    omega
  have hIH := (positiveBoundaryAccepted% nongrowing_emission)
    I L 9 base.admissible_I (by omega) base.mode_I
  simp only [Nat.reduceAdd] at hIH
  rw [base.map_IH 9 (by omega),hi9,hil9,hir10] at hIH
  have hh9 : H 9=17 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
  have hHG := (positiveBoundaryAccepted% nongrowing_emission)
    H L 9 base.admissible_H (by omega) base.mode_H
  simp only [Nat.reduceAdd] at hHG
  rw [base.map_HG 9 (by omega),hh9,hhl9] at hHG
  have hg9 : G 9=14+DecimalDigits.carry H (L-10) := by
    have hbit := (eThreeNinthFolded% port_bit) H L 10 base.admissible_H
    unfold SevenColumn.lowDigit at hHG
    omega
  exact ⟨history,hj8,hj9,hjl10,hjr10,hir10,hi10,hh9,hg9⟩

theorem refine_ten_eighteen_boundary_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) :
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    (columnSum i L 9=18 →
      DecimalDigits.carry (columnSum i L) (L-10)=0 ∧
      columnSum i L 10≤9 ∧ columnSum h L 9=17 ∧
      columnSum g L 9=14+DecimalDigits.carry (columnSum h L) (L-10)) := by
  refine ⟨history,?_⟩
  intro hi9
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,_hmapj,_hmapq,
    _hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth,incoming⟩ := history.2
  have result := ten_eighteen_boundary_word R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n ninth hi7 incoming hi9
  exact result.2.2.2.2.2

theorem refine_ten_terminal_eight_eighteen_boundary_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    (columnSum i L 9=18 →
      DecimalDigits.carry (columnSum i L) (L-10)=0 ∧
      columnSum i L 10≤9 ∧ columnSum h L 9=17 ∧
      columnSum g L 9=14+DecimalDigits.carry (columnSum h L) (L-10)) := by
  have incoming := (refine_ten_terminal_eight_incoming_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  exact ⟨history,(refine_ten_eighteen_boundary_actual
    t tI L N M V K0 W0 v i h g f e a p c s incoming hi7).2⟩

#print axioms ten_eighteen_boundary_word
#print axioms refine_ten_eighteen_boundary_actual
#print axioms refine_ten_terminal_eight_eighteen_boundary_actual

end Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
