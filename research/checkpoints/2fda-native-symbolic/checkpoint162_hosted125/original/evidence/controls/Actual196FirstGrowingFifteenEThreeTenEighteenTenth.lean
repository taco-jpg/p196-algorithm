import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero

/-!
The same original terminal-eight history in the I9=18 branch cannot have
I10=0. This sharpens the already derived I10≤9 interval on the same word.
The double-zero contradiction and its original-successor proof are reused.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenTenth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ten_eighteen_zero_tenth_ports
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hi9 : I 9=18) (hi10 : I 10=0) :
    DecimalDigits.carry H (L-10)=0 ∧ DecimalDigits.carry G (L-10)=0 := by
  have ports := history.previous_ports
  have base := ports.previous_remaining.previous.previous.1
  have h10L : 10<L := by
    have hR := history.ancestor_width
    have hRK := history.previous_head.previous_ancestor.width_step
    have hKS := ports.previous_incoming.width_qj
    have hSL := ports.previous_incoming.width_ji
    omega
  have boundary := ten_eighteen_boundary_word R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi7 incoming hi9
  have hh9 : H 9=17 := boundary.2.2.2.2.2.2.2.1
  have hil10 : DecimalDigits.carry I 10=1 := by
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 9 (by omega)
    change (I 9+DecimalDigits.carry I 9)/10=1
    rw [hi9]
    omega
  have hhl10 : DecimalDigits.carry H 10=1 := by
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 9 (by omega)
    change (H 9+DecimalDigits.carry H 9)/10=1
    rw [hh9]
    omega
  have hir11 := (eThreeNinthFolded% port_bit) I L 11 base.admissible_I
  have hhr11 := (eThreeNinthFolded% port_bit) H L 11 base.admissible_H
  have hgr11 := (eThreeNinthFolded% port_bit) G L 11 base.admissible_G
  have hIH10 := (eThreeNinthFolded% nongrowing_emission) I L 10
    base.admissible_I h10L base.mode_I
  simp only [Nat.reduceAdd] at hIH10
  rw [base.map_IH 10 h10L,hi10,hil10] at hIH10
  have hh10 : H 10≤2 := by
    unfold SevenColumn.lowDigit at hIH10
    omega
  have hHr10 := (eThreeNinthFolded% reverse_frame) H L 10 base.admissible_H h10L
  simp only [Nat.reduceAdd] at hHr10
  have hhr10 : DecimalDigits.carry H (L-10)=0 := by
    unfold SevenColumn.carry at hHr10
    omega
  have hHG10 := (eThreeNinthFolded% nongrowing_emission) H L 10
    base.admissible_H h10L base.mode_H
  simp only [Nat.reduceAdd] at hHG10
  rw [base.map_HG 10 h10L,hhl10] at hHG10
  have hg10 : G 10≤6 := by
    unfold SevenColumn.lowDigit at hHG10
    omega
  have hGr10 := (eThreeNinthFolded% reverse_frame) G L 10 base.admissible_G h10L
  simp only [Nat.reduceAdd] at hGr10
  have hgr10 : DecimalDigits.carry G (L-10)=0 := by
    unfold SevenColumn.carry at hGr10
    omega
  exact ⟨hhr10,hgr10⟩

theorem actual_ten_terminal_eight_eighteen_zero_tenth_impossible
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hi10 : columnSum i L 10=0) : False := by
  have incomingHistory := (refine_ten_terminal_eight_incoming_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,_hmapj,_hmapq,
    _hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth,incoming⟩ := incomingHistory.2
  have both := ten_eighteen_zero_tenth_ports R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n ninth hi7 incoming hi9 hi10
  exact actual_ten_terminal_eight_eighteen_double_zero_impossible
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 both.1 both.2

theorem actual_ten_terminal_eight_eighteen_tenth_bounds
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 9=18 → 1≤columnSum i L 10 ∧ columnSum i L 10≤9) := by
  refine ⟨history,?_⟩
  intro hi9
  have boundary := (refine_ten_terminal_eight_eighteen_boundary_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2 hi9
  have hne : columnSum i L 10≠0 := by
    intro hi10
    exact actual_ten_terminal_eight_eighteen_zero_tenth_impossible
      t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hi10
  exact ⟨by omega,boundary.2.1⟩

#print axioms ten_eighteen_zero_tenth_ports
#print axioms actual_ten_terminal_eight_eighteen_zero_tenth_impossible
#print axioms actual_ten_terminal_eight_eighteen_tenth_bounds
end Actual196FirstGrowingFifteenEThreeTenEighteenTenth
