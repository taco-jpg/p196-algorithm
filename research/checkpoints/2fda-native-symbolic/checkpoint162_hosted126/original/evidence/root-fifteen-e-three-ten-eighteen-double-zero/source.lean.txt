import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
import P196.Actual196C2BOneFourteenEightTerminalObstruction

/-!
A same-history consequence of the I9=18 branch when both following
H/G reverse ports are zero. The actual endpoint retains the original
terminal-eight entrance and obtains C7=14,C8=8 on that SAME C row.
Source-only until the exact original native checks pass.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196C2BOneHighSeventhTerminalEight

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ten_eighteen_double_zero_word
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
    (hhr10 : DecimalDigits.carry H (L-10)=0)
    (hgr10 : DecimalDigits.carry G (L-10)=0) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧ C 7=14 ∧ C 8=8 := by
  have ports := history.previous_ports
  have base := ports.previous_remaining.previous.previous.1
  have h9L : 9<L := by
    have hR := history.ancestor_width
    have hRK := history.previous_head.previous_ancestor.width_step
    have hKS := ports.previous_incoming.width_qj
    have hSL := ports.previous_incoming.width_ji
    omega
  have h8N : 8<N := by have hLN := base.width_EA; omega
  have h8M : 8<M := by have hNM := base.width_AP; omega
  have h8V : 8<V := by have hMV := base.width_PC; omega
  have bound := ten_eighteen_boundary_word R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi7 incoming hi9
  have hg9 : G 9=14 := by
    simpa only [hhr10,Nat.add_zero] using bound.2.2.2.2.2.2.2.2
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
  simp only [Nat.reduceAdd] at hGF8
  rw [base.map_GF 8 (by omega),hg8,hgl8,hgr9] at hGF8
  have hf8 : F 8=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF8
  have hGF9 := (eThreeNinthFolded% nongrowing_emission) G L 9
    base.admissible_G h9L base.mode_G
  simp only [Nat.reduceAdd] at hGF9
  rw [base.map_GF 9 h9L,hg9,hgl9,hgr10] at hGF9
  have hf9 : F 9=8 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF9
  have hFr9 := (eThreeNinthFolded% reverse_frame) F L 9 base.admissible_F h9L
  simp only [Nat.reduceAdd] at hFr9
  rw [hf9] at hFr9
  have hfr9 : DecimalDigits.carry F (L-9)=0 := by
    have hb := (eThreeNinthFolded% port_bit) F L 10 base.admissible_F
    unfold SevenColumn.carry at hFr9
    omega
  have hFr8 := (eThreeNinthFolded% reverse_frame) F L 8
    base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hFr8
  rw [hf8,hfr9] at hFr8
  have hfr8 : DecimalDigits.carry F (L-8)=0 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hFr8.symm
  have heSeven : E 7=3 := by
    simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using he7
  have haSeven : A 7=6 := by
    simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using ha7
  have hpSeven : P 7=7 := by
    simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using hp7
  have hcSeven : C 7=14 := by
    simpa only [hgr8,hfr8,Nat.reduceMul,Nat.reduceAdd] using hc7
  have hfl9 : DecimalDigits.carry F 9=1 := by
    change (F 8+DecimalDigits.carry F 8)/10=1
    rw [hf8,hfl8]
  have hFE8 := (eThreeNinthFolded% nongrowing_emission) F L 8
    base.admissible_F (by omega) base.mode_F
  simp only [Nat.reduceAdd] at hFE8
  rw [base.map_FE 8 (by omega),hf8,hfl8,hfr9] at hFE8
  have he8 : E 8=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE8
  have hFE9 := (eThreeNinthFolded% nongrowing_emission) F L 9
    base.admissible_F h9L base.mode_F
  simp only [Nat.reduceAdd] at hFE9
  rw [base.map_FE 9 h9L,hf9,hfl9] at hFE9
  have he9 : 17≤E 9 := by
    have hb := (eThreeNinthFolded% port_bit) F L 10 base.admissible_F
    unfold SevenColumn.lowDigit at hFE9
    omega
  have hEr9 := (eThreeNinthFolded% reverse_frame) E L 9 base.admissible_E h9L
  simp only [Nat.reduceAdd] at hEr9
  have her9 : DecimalDigits.carry E (L-9)=1 := by
    have hb := (eThreeNinthFolded% port_bit) E L 10 base.admissible_E
    have hvalue := base.admissible_E.2.2.1 9 h9L
    unfold SevenColumn.carry at hEr9
    omega
  have hEr8 := (eThreeNinthFolded% reverse_frame) E L 8
    base.admissible_E (by omega)
  simp only [Nat.reduceAdd] at hEr8
  rw [he8,her9] at hEr8
  have her8 : DecimalDigits.carry E (L-8)=1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hEr8.symm
  have hel8 : DecimalDigits.carry E 8=0 := by
    have hb := DecimalDigits.carry_bounded E L base.admissible_E.2.2.1 7 (by omega)
    change (E 7+DecimalDigits.carry E 7)/10=0
    rw [heSeven]
    omega
  have hEA8 := (eThreeNinthFolded% growing_emission) E L 8
    base.admissible_E (by omega) (by decide) base.mode_E
  simp only [Nat.reduceSub] at hEA8
  rw [base.map_EA 8 h8N,he8,hel8,heSeven,her8] at hEA8
  have ha8 : A 8=13 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA8
  have hAr8 := (eThreeNinthFolded% reverse_frame) A N 8 base.admissible_A h8N
  simp only [Nat.reduceAdd] at hAr8
  rw [ha8] at hAr8
  have har8 : DecimalDigits.carry A (N-8)=1 := by
    have hb := (eThreeNinthFolded% port_bit) A N 9 base.admissible_A
    unfold SevenColumn.carry at hAr8
    omega
  have hal8 : DecimalDigits.carry A 8=0 := by
    have hb := DecimalDigits.carry_bounded A N base.admissible_A.2.2.1 7 (by omega)
    change (A 7+DecimalDigits.carry A 7)/10=0
    rw [haSeven]
    omega
  have hAP8 := (eThreeNinthFolded% growing_emission) A N 8
    base.admissible_A h8N (by decide) base.mode_A
  simp only [Nat.reduceSub] at hAP8
  rw [base.map_AP 8 h8M,ha8,hal8,haSeven,har8] at hAP8
  have hp8 : P 8=10 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hAP8
  have hPr8 := (eThreeNinthFolded% reverse_frame) P M 8 base.admissible_P h8M
  simp only [Nat.reduceAdd] at hPr8
  rw [hp8] at hPr8
  have hpr8 : DecimalDigits.carry P (M-8)=1 := by
    have hb := (eThreeNinthFolded% port_bit) P M 9 base.admissible_P
    unfold SevenColumn.carry at hPr8
    omega
  have hpl8 : DecimalDigits.carry P 8=0 := by
    have hb := DecimalDigits.carry_bounded P M base.admissible_P.2.2.1 7 (by omega)
    change (P 7+DecimalDigits.carry P 7)/10=0
    rw [hpSeven]
    omega
  have hPC8 := (eThreeNinthFolded% growing_emission) P M 8
    base.admissible_P h8M (by decide) base.mode_P
  simp only [Nat.reduceSub] at hPC8
  rw [base.map_PC 8 h8V,hp8,hpl8,hpSeven,hpr8] at hPC8
  have hc8 : C 8=8 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC8
  exact ⟨history,hcSeven,hc8⟩

theorem actual_ten_terminal_eight_eighteen_double_zero
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18)
    (hhr10 : DecimalDigits.carry (columnSum h L) (L-10)=0)
    (hgr10 : DecimalDigits.carry (columnSum g L) (L-10)=0) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧ columnSum c V 7=14 ∧ columnSum c V 8=8 := by
  obtain ⟨_old,_hi8,_hir9,_hh8,_hhr9,hg8,hgr9,_tail⟩ :=
    actual_ten_terminal_eight_next t tI L N M V K0 W0 v i h g f e a p c s
      history hi7 hs5
  have incomingHistory := (refine_ten_terminal_eight_incoming_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,_hmapj,_hmapq,
    _hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth,incoming⟩ := incomingHistory.2
  have result := ten_eighteen_double_zero_word R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n ninth hi7 incoming hi9 hg8 hgr9 hhr10 hgr10
  exact ⟨history,result.2⟩


theorem actual_ten_terminal_eight_eighteen_double_zero_impossible
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18)
    (hhr10 : DecimalDigits.carry (columnSum h L) (L-10)=0)
    (hgr10 : DecimalDigits.carry (columnSum g L) (L-10)=0) : False := by
  have saved := history
  have columns := (actual_ten_terminal_eight_eighteen_double_zero
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hhr10 hgr10).2
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,_hmapj,_hmapq,
    _hgrowj,_hgrowq,_frame,_extension,ports,
    _r,_R,_x,_y,_z,_v0,_w,_n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,_ninth⟩ := history.2
  have hc6 : columnSum c V 6=9 := by
    simpa only [ports.original_three,Nat.reduceAdd] using ports.previous_remaining.c_six
  exact Actual196C2BOneFourteenEightTerminalObstruction.actual_fourteen_eight_impossible
    t L N M V K0 W0 v e a p c s saved.1.1 saved.1.2.1
    ports.previous_remaining.previous.sixth.original_v_zero
    hc6 columns.1 columns.2 hs5

theorem actual_ten_terminal_eight_eighteen_reverse_restriction
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 9=18 →
      DecimalDigits.carry (columnSum h L) (L-10)=1 ∨
      DecimalDigits.carry (columnSum g L) (L-10)=1) := by
  refine ⟨history,?_⟩
  intro hi9
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,_hmapj,_hmapq,
    _hgrowj,_hgrowq,_frame,_extension,ports,
    _r,_R,_x,_y,_z,_v0,_w,_n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,_ninth⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have hhb := (eThreeNinthFolded% port_bit) (columnSum h L) L 10 base.admissible_H
  have hgb := (eThreeNinthFolded% port_bit) (columnSum g L) L 10 base.admissible_G
  by_cases hh : DecimalDigits.carry (columnSum h L) (L-10)=0
  · have hg : DecimalDigits.carry (columnSum g L) (L-10)≠0 := by
      intro hg
      exact actual_ten_terminal_eight_eighteen_double_zero_impossible
        t tI L N M V K0 W0 v i h g f e a p c s saved hi7 hs5 hi9 hh hg
    exact Or.inr (by omega)
  · exact Or.inl (by omega)

#print axioms ten_eighteen_double_zero_word
#print axioms actual_ten_terminal_eight_eighteen_double_zero

#print axioms actual_ten_terminal_eight_eighteen_double_zero_impossible
#print axioms actual_ten_terminal_eight_eighteen_reverse_restriction

end Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero
