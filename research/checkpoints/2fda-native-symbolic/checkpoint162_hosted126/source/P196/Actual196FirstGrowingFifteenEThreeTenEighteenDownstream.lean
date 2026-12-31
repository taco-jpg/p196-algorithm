import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero

/-!
The selected I9=18 history has only two surviving SAME-C ninth-column
patterns at the original terminal-eight entrance. The earlier double-zero
exclusion supplies the H/G reverse-port disjunction. Both surviving arms
remain explicit; no whole I18 or actual196 obstruction is claimed.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenDownstream

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero
open Actual196C2BOneHighSeventhTerminalEight

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ten_eighteen_downstream_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hi9 : I 9=18) (hg8 : G 8=9)
    (hgr9 : DecimalDigits.carry G (L-9)=1)
    (nonzero : DecimalDigits.carry H (L-10)=1 ∨
      DecimalDigits.carry G (L-10)=1) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    ((C 7=15 ∧ C 8=10 ∧ 6≤C 9 ∧ C 9≤10) ∨
     (C 7=14 ∧ C 8=8) ∨
     (C 7=14 ∧ C 8=17 ∧ C 9=2)) := by
  have ports := history.previous_ports
  have base := ports.previous_remaining.previous.previous.1
  have h9L : 9<L := by
    have hR := history.ancestor_width
    have hRK := history.previous_head.previous_ancestor.width_step
    have hKS := ports.previous_incoming.width_qj
    have hSL := ports.previous_incoming.width_ji
    omega
  have h9N : 9<N := by have hLN := base.width_EA; omega
  have h9M : 9<M := by have hNM := base.width_AP; omega
  have h9V : 9<V := by have hMV := base.width_PC; omega
  have boundary := ten_eighteen_boundary_word R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi7 incoming hi9
  have hg9 := boundary.2.2.2.2.2.2.2.2
  obtain ⟨_hh7,hg7,hf7,he7,ha7,hp7,hc7⟩ := ports.ten_tail hi7
  have hGr8 := (eThreeNinthFolded% reverse_frame) G L 8 base.admissible_G (by omega)
  simp only [Nat.reduceAdd] at hGr8
  rw [hg8,hgr9] at hGr8
  have hgr8 : DecimalDigits.carry G (L-8)=1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hGr8.symm
  have hfSeven : F 7=11 := by simpa only [hgr8,Nat.reduceAdd] using hf7
  have hgl8 : DecimalDigits.carry G 8=0 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 7 (by omega)
    change (G 7+DecimalDigits.carry G 7)/10=0
    rw [hg7]
    omega
  have hfl8 : DecimalDigits.carry F 8=1 := by
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 7 (by omega)
    change (F 7+DecimalDigits.carry F 7)/10=1
    rw [hfSeven]
    omega
  have hgl9 : DecimalDigits.carry G 9=0 := by
    change (G 8+DecimalDigits.carry G 8)/10=0
    rw [hg8,hgl8]
  have hGF8 := (eThreeNinthFolded% nongrowing_emission) G L 8
    base.admissible_G (by omega) base.mode_G
  have hGF9 := (eThreeNinthFolded% nongrowing_emission) G L 9
    base.admissible_G h9L base.mode_G
  simp only [Nat.reduceAdd] at hGF8 hGF9
  rw [base.map_GF 8 (by omega),hg8,hgl8,hgr9] at hGF8
  rw [base.map_GF 9 h9L,hg9,hgl9] at hGF9
  have hf8 : F 8=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF8
  have hhr10bit := (eThreeNinthFolded% port_bit) H L 10 base.admissible_H
  have hgr10bit := (eThreeNinthFolded% port_bit) G L 10 base.admissible_G
  have hf9 : F 9=8+2*DecimalDigits.carry H (L-10)+DecimalDigits.carry G (L-10) := by
    unfold SevenColumn.lowDigit at hGF9
    omega
  have hf9lo : 9≤F 9 := by rcases nonzero with hh | hg <;> omega
  have hf9hi : F 9≤11 := by omega
  have hfl9 : DecimalDigits.carry F 9=1 := by
    change (F 8+DecimalDigits.carry F 8)/10=1
    rw [hf8,hfl8]
  have hfr9bit := (eThreeNinthFolded% port_bit) F L 9 base.admissible_F
  have hfr10bit := (eThreeNinthFolded% port_bit) F L 10 base.admissible_F
  have her9bit := (eThreeNinthFolded% port_bit) E L 9 base.admissible_E
  have her10bit := (eThreeNinthFolded% port_bit) E L 10 base.admissible_E
  have har9bit := (eThreeNinthFolded% port_bit) A N 9 base.admissible_A
  have har10bit := (eThreeNinthFolded% port_bit) A N 10 base.admissible_A
  have hpr9bit := (eThreeNinthFolded% port_bit) P M 9 base.admissible_P
  have hpr10bit := (eThreeNinthFolded% port_bit) P M 10 base.admissible_P
  have hel7bit := DecimalDigits.carry_bounded E L base.admissible_E.2.2.1 7 (by omega)
  have hal7bit := DecimalDigits.carry_bounded A N base.admissible_A.2.2.1 7 (by omega)
  have hpl7bit := DecimalDigits.carry_bounded P M base.admissible_P.2.2.1 7 (by omega)
  have hFr8 := (eThreeNinthFolded% reverse_frame) F L 8 base.admissible_F (by omega)
  have hFr9 := (eThreeNinthFolded% reverse_frame) F L 9 base.admissible_F h9L
  have hEr8 := (eThreeNinthFolded% reverse_frame) E L 8 base.admissible_E (by omega)
  have hEr9 := (eThreeNinthFolded% reverse_frame) E L 9 base.admissible_E h9L
  have hAr8 := (eThreeNinthFolded% reverse_frame) A N 8 base.admissible_A (by omega)
  have hAr9 := (eThreeNinthFolded% reverse_frame) A N 9 base.admissible_A h9N
  have hPr8 := (eThreeNinthFolded% reverse_frame) P M 8 base.admissible_P (by omega)
  have hPr9 := (eThreeNinthFolded% reverse_frame) P M 9 base.admissible_P h9M
  simp only [Nat.reduceAdd] at hFr8 hFr9 hEr8 hEr9 hAr8 hAr9 hPr8 hPr9
  rw [hf8] at hFr8
  have hFE8 := (eThreeNinthFolded% nongrowing_emission) F L 8
    base.admissible_F (by omega) base.mode_F
  have hFE9 := (eThreeNinthFolded% nongrowing_emission) F L 9
    base.admissible_F h9L base.mode_F
  simp only [Nat.reduceAdd] at hFE8 hFE9
  rw [base.map_FE 8 (by omega),hf8,hfl8] at hFE8
  rw [base.map_FE 9 h9L,hfl9] at hFE9
  have hEA8 := (eThreeNinthFolded% growing_emission) E L 8
    base.admissible_E (by omega) (by decide) base.mode_E
  have hEA9 := (eThreeNinthFolded% growing_emission) E L 9
    base.admissible_E h9L (by decide) base.mode_E
  have hAP8 := (eThreeNinthFolded% growing_emission) A N 8
    base.admissible_A (by omega) (by decide) base.mode_A
  have hAP9 := (eThreeNinthFolded% growing_emission) A N 9
    base.admissible_A h9N (by decide) base.mode_A
  have hPC8 := (eThreeNinthFolded% growing_emission) P M 8
    base.admissible_P (by omega) (by decide) base.mode_P
  have hPC9 := (eThreeNinthFolded% growing_emission) P M 9
    base.admissible_P h9M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hEA8 hEA9 hAP8 hAP9 hPC8 hPC9
  rw [base.map_EA 8 (by omega)] at hEA8
  rw [base.map_EA 9 h9N] at hEA9
  rw [base.map_AP 8 (by omega)] at hAP8
  rw [base.map_AP 9 h9M] at hAP9
  rw [base.map_PC 8 (by omega)] at hPC8
  rw [base.map_PC 9 h9V] at hPC9
  refine ⟨history,?_⟩
  by_cases hfr9 : DecimalDigits.carry F (L-9)=0
  · have hfr8 : DecimalDigits.carry F (L-8)=0 := by
      simpa only [hfr9,SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hFr8.symm
    have hfNine : F 9=9 := by
      rw [hfr9] at hFr9
      unfold SevenColumn.carry at hFr9
      omega
    have hfr10 : DecimalDigits.carry F (L-10)=0 := by
      rw [hfr9,hfNine] at hFr9
      unfold SevenColumn.carry at hFr9
      omega
    have heSeven : E 7=3 := by
      simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using he7
    have haSeven : A 7=6 := by
      simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using ha7
    have hpSeven : P 7=7 := by
      simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using hp7
    have hcSeven : C 7=14 := by
      simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using hc7
    have he8 : E 8=9 := by
      simpa only [hfr9,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE8
    have he9 : E 9=9 := by
      simpa only [hfNine,hfr10,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE9
    have hel8 : DecimalDigits.carry E 8=0 := by
      change (E 7+DecimalDigits.carry E 7)/10=0
      rw [heSeven]
      omega
    have hel9 : DecimalDigits.carry E 9=0 := by
      change (E 8+DecimalDigits.carry E 8)/10=0
      rw [he8,hel8]
    have hal8 : DecimalDigits.carry A 8=0 := by
      change (A 7+DecimalDigits.carry A 7)/10=0
      rw [haSeven]
      omega
    have hpl8 : DecimalDigits.carry P 8=0 := by
      change (P 7+DecimalDigits.carry P 7)/10=0
      rw [hpSeven]
      omega
    by_cases her9 : DecimalDigits.carry E (L-9)=0
    · have her8 : DecimalDigits.carry E (L-8)=0 := by
        rw [he8,her9] at hEr8
        simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hEr8.symm
      have ha8 : A 8=12 := by
        simpa only [he8,hel8,heSeven,her8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA8
      have ha9 : A 9=18 := by
        simpa only [he9,hel9,he8,her9,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA9
      have har8 : DecimalDigits.carry A (N-8)=1 := by
        rw [ha8] at hAr8
        unfold SevenColumn.carry at hAr8
        omega
      have har9 : DecimalDigits.carry A (N-9)=1 := by
        rw [ha9] at hAr9
        unfold SevenColumn.carry at hAr9
        omega
      have hal9 : DecimalDigits.carry A 9=1 := by
        change (A 8+DecimalDigits.carry A 8)/10=1
        rw [ha8,hal8]
      have hp8 : P 8=9 := by
        simpa only [ha8,hal8,haSeven,har8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hAP8
      have hp9 : P 9=12 := by
        simpa only [ha9,hal9,ha8,har9,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hAP9
      have hpr9 : DecimalDigits.carry P (M-9)=1 := by
        rw [hp9] at hPr9
        unfold SevenColumn.carry at hPr9
        omega
      have hpr8 : DecimalDigits.carry P (M-8)=1 := by
        rw [hp8,hpr9] at hPr8
        simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hPr8.symm
      have hpl9 : DecimalDigits.carry P 9=0 := by
        change (P 8+DecimalDigits.carry P 8)/10=0
        rw [hp8,hpl8]
      have hc8 : C 8=17 := by
        simpa only [hp8,hpl8,hpSeven,hpr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC8
      have hc9 : C 9=2 := by
        simpa only [hp9,hpl9,hp8,hpr9,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC9
      exact Or.inr (Or.inr ⟨hcSeven,hc8,hc9⟩)
    · have herOne : DecimalDigits.carry E (L-9)=1 := by omega
      have her8 : DecimalDigits.carry E (L-8)=1 := by
        rw [he8,herOne] at hEr8
        simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hEr8.symm
      have ha8 : A 8=13 := by
        simpa only [he8,hel8,heSeven,her8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA8
      have har8 : DecimalDigits.carry A (N-8)=1 := by
        rw [ha8] at hAr8
        unfold SevenColumn.carry at hAr8
        omega
      have hp8 : P 8=10 := by
        simpa only [ha8,hal8,haSeven,har8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hAP8
      have hpr8 : DecimalDigits.carry P (M-8)=1 := by
        rw [hp8] at hPr8
        unfold SevenColumn.carry at hPr8
        omega
      have hc8 : C 8=8 := by
        simpa only [hp8,hpl8,hpSeven,hpr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC8
      exact Or.inr (Or.inl ⟨hcSeven,hc8⟩)
  · have hfrOne : DecimalDigits.carry F (L-9)=1 := by omega
    have hfr8 : DecimalDigits.carry F (L-8)=1 := by
      simpa only [hfrOne,SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hFr8.symm
    have heSeven : E 7=4 := by
      simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using he7
    have haSeven : A 7=7 := by
      simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using ha7
    have hpSeven : P 7=8 := by
      simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using hp7
    have hcSeven : C 7=15 := by
      simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using hc7
    have he8 : E 8=0 := by
      simpa only [hfrOne,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE8
    have he9 : E 9≤4 := by
      rw [hfrOne] at hFr9
      unfold SevenColumn.carry at hFr9
      unfold SevenColumn.lowDigit at hFE9
      omega
    have her9 : DecimalDigits.carry E (L-9)=0 := by
      unfold SevenColumn.carry at hEr9
      omega
    have her8 : DecimalDigits.carry E (L-8)=0 := by
      rw [he8,her9] at hEr8
      simpa only [SevenColumn.carry,Nat.add_zero,Nat.reduceDiv] using hEr8.symm
    have hel8 : DecimalDigits.carry E 8=0 := by
      change (E 7+DecimalDigits.carry E 7)/10=0
      rw [heSeven]
      omega
    have hel9 : DecimalDigits.carry E 9=0 := by
      change (E 8+DecimalDigits.carry E 8)/10=0
      rw [he8,hel8]
    have hal8 : DecimalDigits.carry A 8=0 := by
      change (A 7+DecimalDigits.carry A 7)/10=0
      rw [haSeven]
      omega
    have hpl8 : DecimalDigits.carry P 8=0 := by
      change (P 7+DecimalDigits.carry P 7)/10=0
      rw [hpSeven]
      omega
    have ha8 : A 8=4 := by
      simpa only [he8,hel8,heSeven,her8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA8
    have ha9 : A 9=E 9 := by
      rw [hel9,he8,her9] at hEA9
      unfold SevenColumn.lowDigit at hEA9
      omega
    have har8 : DecimalDigits.carry A (N-8)=0 := by
      rw [ha8] at hAr8
      unfold SevenColumn.carry at hAr8
      omega
    have har9 : DecimalDigits.carry A (N-9)=0 := by
      rw [ha9] at hAr9
      unfold SevenColumn.carry at hAr9
      omega
    have hal9 : DecimalDigits.carry A 9=0 := by
      change (A 8+DecimalDigits.carry A 8)/10=0
      rw [ha8,hal8]
    have hp8 : P 8=11 := by
      simpa only [ha8,hal8,haSeven,har8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hAP8
    have hp9 : P 9=E 9+4 := by
      rw [ha9,hal9,ha8,har9] at hAP9
      unfold SevenColumn.lowDigit at hAP9
      omega
    have hpr8 : DecimalDigits.carry P (M-8)=1 := by
      rw [hp8] at hPr8
      unfold SevenColumn.carry at hPr8
      omega
    have hpr9 : DecimalDigits.carry P (M-9)=0 := by
      rw [hp9] at hPr9
      unfold SevenColumn.carry at hPr9
      omega
    have hpl9 : DecimalDigits.carry P 9=1 := by
      change (P 8+DecimalDigits.carry P 8)/10=1
      rw [hp8,hpl8]
    have hc8 : C 8=10 := by
      simpa only [hp8,hpl8,hpSeven,hpr8,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC8
    have hc9 : C 9=E 9+6 := by
      rw [hp9,hpl9,hp8,hpr9] at hPC9
      unfold SevenColumn.lowDigit at hPC9
      omega
    exact Or.inl ⟨hcSeven,hc8,by omega,by omega⟩

theorem actual_ten_terminal_eight_eighteen_downstream
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    ((columnSum c V 7=15 ∧ columnSum c V 8=10 ∧
      6≤columnSum c V 9 ∧ columnSum c V 9≤10) ∨
     (columnSum c V 7=14 ∧ columnSum c V 8=17 ∧ columnSum c V 9=2)) := by
  have saved := history
  obtain ⟨_old,_hi8,_hir9,_hh8,_hhr9,hg8,hgr9,_tail⟩ :=
    actual_ten_terminal_eight_next t tI L N M V K0 W0 v i h g f e a p c s
      history hi7 hs5
  have nonzero := (actual_ten_terminal_eight_eighteen_reverse_restriction
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2 hi9
  have incomingHistory := (refine_ten_terminal_eight_incoming_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,_hmapj,_hmapq,
    _hgrowj,_hgrowq,_frame,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth,incoming⟩ := incomingHistory.2
  have columns := (ten_eighteen_downstream_word R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n ninth hi7 incoming hi9 hg8 hgr9 nonzero).2
  refine ⟨saved,?_⟩
  rcases columns with high | bad | low
  · exact Or.inl high
  · have hc6 : columnSum c V 6=9 := by
      simpa only [ports.original_three,Nat.reduceAdd] using ports.previous_remaining.c_six
    exact False.elim (Actual196C2BOneFourteenEightTerminalObstruction.actual_fourteen_eight_impossible
      t L N M V K0 W0 v e a p c s saved.1.1 saved.1.2.1
      ports.previous_remaining.previous.sixth.original_v_zero
      hc6 bad.1 bad.2 hs5)
  · exact Or.inr low

#print axioms ten_eighteen_downstream_word
#print axioms actual_ten_terminal_eight_eighteen_downstream
end Actual196FirstGrowingFifteenEThreeTenEighteenDownstream
