import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
import P196.Actual196C2BOneHighSeventhTerminalEight

/-!
High C7=15: correlated tenth-column ports in the same actual history.
The existing low-arm coupling's carry extraction is reused with attribution;
The high-arm table excludes I10=1; the earlier zero bound retains its attribution.
The corrected table preserves I10=2 and both I10=7 reverse-port cases.
No low-arm or global exclusion is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth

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

def HighTenthPorts (i f9 fr10 : Nat) : Prop :=
  (i=2 ∧ f9=9 ∧ fr10=1) ∨
  (i=3 ∧ f9=9 ∧ fr10=1) ∨
  (i=4 ∧ f9=10 ∧ fr10=0) ∨
  (i=5 ∧ f9=10 ∧ (fr10=0 ∨ fr10=1)) ∨
  (i=6 ∧ ((f9=10 ∧ (fr10=0 ∨ fr10=1)) ∨ (f9=11 ∧ fr10=0))) ∨
  (i=7 ∧ f9=11 ∧ (fr10=0 ∨ fr10=1)) ∨
  (i=8 ∧ f9=11 ∧ fr10=1) ∨
  (i=9 ∧ f9=10 ∧ fr10=0)

theorem high_tenth_scalar
    (i h g f u v w z hr10 gr10 fr10 f9 : Nat)
    (hi : i≤9) (hu : u≤1) (hv : v≤1) (hw : w≤1) (hz : z≤1)
    (hIcarry : SevenColumn.carry i u=0)
    (hIH : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i u)
    (hHG : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h v)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g w)
    (hHcarry : hr10=SevenColumn.carry h v)
    (hGcarry : gr10=SevenColumn.carry g w)
    (hFcarry : fr10=SevenColumn.carry f z)
    (hF9 : f9=8+2*hr10+gr10)
    (hhigh : SevenColumn.carry f9 fr10=1) :
    HighTenthPorts i f9 fr10 := by
  have hiCases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨
      i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  have huCases : u=0 ∨ u=1 := by omega
  have hvCases : v=0 ∨ v=1 := by omega
  have hwCases : w=0 ∨ w=1 := by omega
  have hzCases : z=0 ∨ z=1 := by omega
  subst h
  subst g
  subst f
  subst hr10
  subst gr10
  subst fr10
  subst f9
  rcases hiCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    rcases hvCases with rfl | rfl <;>
    rcases hwCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl
  all_goals simp_all [HighTenthPorts, SevenColumn.carry, SevenColumn.lowDigit]

theorem ten_eighteen_high_successor_tenth_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hi9 : I 9=18) (hg8 : G 8=9)
    (hgr9 : DecimalDigits.carry G (L-9)=1) (hc7 : C 7=15) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    HighTenthPorts (I 10) (F 9) (DecimalDigits.carry F (L-10)) := by
  have ports := history.previous_ports
  have base := ports.previous_remaining.previous.previous.1
  have h10L : 10<L := by
    have hR := history.ancestor_width
    have hRK := history.previous_head.previous_ancestor.width_step
    have hKS := ports.previous_incoming.width_qj
    have hSL := ports.previous_incoming.width_ji
    omega
  obtain ⟨_same,_hj8,_hj9,_hjl10,_hjr10,hir10,hi10upper,hh9,hg9⟩ :=
    ten_eighteen_boundary_word R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n history hi7 incoming hi9
  obtain ⟨_hh7,hg7,_hf7,_he7,_ha7,_hp7,hc7formula⟩ := ports.ten_tail hi7
  have hGr8 := (eThreeNinthFolded% reverse_frame) G L 8
    base.admissible_G (by omega)
  simp only [Nat.reduceAdd] at hGr8
  rw [hg8,hgr9] at hGr8
  have hgr8 : DecimalDigits.carry G (L-8)=1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hGr8.symm
  have hfr8 : DecimalDigits.carry F (L-8)=1 := by
    rw [hc7,hgr8] at hc7formula
    omega
  have hgl8 : DecimalDigits.carry G 8=0 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 7 (by omega)
    change (G 7+DecimalDigits.carry G 7)/10=0
    rw [hg7]
    omega
  have hgl9 : DecimalDigits.carry G 9=0 := by
    change (G 8+DecimalDigits.carry G 8)/10=0
    rw [hg8,hgl8]
    all_goals decide +kernel
  have hGF8 := (eThreeNinthFolded% nongrowing_emission) G L 8
    base.admissible_G (by omega) base.mode_G
  simp only [Nat.reduceAdd] at hGF8
  rw [base.map_GF 8 (by omega),hg8,hgl8,hgr9] at hGF8
  have hf8 : F 8=9 := by
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF8
  have hFr8 := (eThreeNinthFolded% reverse_frame) F L 8
    base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hFr8
  rw [hf8,hfr8] at hFr8
  have hfr9bit := (eThreeNinthFolded% port_bit) F L 9 base.admissible_F
  have hfr9 : DecimalDigits.carry F (L-9)=1 := by
    unfold SevenColumn.carry at hFr8
    omega
  have hhr10bit := (eThreeNinthFolded% port_bit) H L 10 base.admissible_H
  have hgr10bit := (eThreeNinthFolded% port_bit) G L 10 base.admissible_G
  have hGF9 := (eThreeNinthFolded% nongrowing_emission) G L 9
    base.admissible_G (by omega) base.mode_G
  simp only [Nat.reduceAdd] at hGF9
  rw [base.map_GF 9 (by omega),hg9,hgl9] at hGF9
  have hf9formula :
      F 9=8+2*DecimalDigits.carry H (L-10)+DecimalDigits.carry G (L-10) := by
    unfold SevenColumn.lowDigit at hGF9
    omega
  have hFr9 := (eThreeNinthFolded% reverse_frame) F L 9
    base.admissible_F (by omega)
  simp only [Nat.reduceAdd] at hFr9
  rw [hfr9] at hFr9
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
  have hgl10 : DecimalDigits.carry G 10=1 := by
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 9 (by omega)
    change (G 9+DecimalDigits.carry G 9)/10=1
    rw [hg9]
    omega
  have hir11 := (eThreeNinthFolded% port_bit) I L 11 base.admissible_I
  have hhr11 := (eThreeNinthFolded% port_bit) H L 11 base.admissible_H
  have hgr11 := (eThreeNinthFolded% port_bit) G L 11 base.admissible_G
  have hfr11 := (eThreeNinthFolded% port_bit) F L 11 base.admissible_F
  have hIr10 := (eThreeNinthFolded% reverse_frame) I L 10
    base.admissible_I h10L
  have hGr10 := (eThreeNinthFolded% reverse_frame) G L 10
    base.admissible_G h10L
  have hHr10 := (eThreeNinthFolded% reverse_frame) H L 10
    base.admissible_H h10L
  have hFr10 := (eThreeNinthFolded% reverse_frame) F L 10
    base.admissible_F h10L
  simp only [Nat.reduceAdd] at hIr10 hHr10 hGr10 hFr10
  rw [hir10] at hIr10
  have hIH10 := (eThreeNinthFolded% nongrowing_emission) I L 10
    base.admissible_I h10L base.mode_I
  have hHG10 := (eThreeNinthFolded% nongrowing_emission) H L 10
    base.admissible_H h10L base.mode_H
  have hGF10 := (eThreeNinthFolded% nongrowing_emission) G L 10
    base.admissible_G h10L base.mode_G
  simp only [Nat.reduceAdd] at hIH10 hHG10 hGF10
  rw [base.map_IH 10 h10L,hil10] at hIH10
  rw [base.map_HG 10 h10L,hhl10] at hHG10
  rw [base.map_GF 10 h10L,hgl10] at hGF10
  have result := high_tenth_scalar
    (I 10) (H 10) (G 10) (F 10)
    (DecimalDigits.carry I (L-11)) (DecimalDigits.carry H (L-11))
    (DecimalDigits.carry G (L-11)) (DecimalDigits.carry F (L-11))
    (DecimalDigits.carry H (L-10)) (DecimalDigits.carry G (L-10))
    (DecimalDigits.carry F (L-10)) (F 9)
    hi10upper (by omega) (by omega) (by omega) (by omega)
    hIr10 hIH10 hHG10 hGF10 hHr10.symm hGr10.symm hFr10.symm
    hf9formula hFr9
  exact ⟨history,result⟩

theorem actual_ten_eighteen_high_successor_tenth
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=15) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    HighTenthPorts (columnSum i L 10) (columnSum f L 9)
      (DecimalDigits.carry (columnSum f L) (L-10)) ∧
    2≤columnSum i L 10 ∧ columnSum i L 10≤9 := by
  have saved := history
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
  have result := ten_eighteen_high_successor_tenth_word R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n ninth hi7 incoming hi9 hg8 hgr9
    hc7
  refine ⟨saved,result.2,?_⟩
  have hcases := result.2
  unfold HighTenthPorts at hcases
  rcases hcases with hh | hh | hh | hh | hh | hh | hh | hh <;> omega

#print axioms high_tenth_scalar
#print axioms ten_eighteen_high_successor_tenth_word
#print axioms actual_ten_eighteen_high_successor_tenth

end Actual196FirstGrowingFifteenEThreeTenEighteenHighTenth
