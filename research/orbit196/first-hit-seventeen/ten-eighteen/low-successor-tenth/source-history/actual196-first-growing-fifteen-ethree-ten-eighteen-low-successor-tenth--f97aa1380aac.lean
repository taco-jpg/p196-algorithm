import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext
import P196.Actual196FirstGrowingFifteenEThreeTenEighteenTenth

/-!
Refine only the low original-successor arm of the SAME I9=18 history.
Its C7=14 boundary fixes three adjacent reverse ports and restricts I10
to 1, 2, 4 or 9. The C7=15 arm remains unchanged and explicit.
No whole I18 or global actual-orbit exclusion is asserted.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero
open Actual196FirstGrowingFifteenEThreeTenEighteenTenth
open Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext
open Actual196C2BOneHighSeventhTerminalEight

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem three_nongrowing_low_reverse_cases
    (i h g f u v w z : Nat)
    (hi : 1≤i) (hi9 : i≤9)
    (hu : u≤1) (hv : v≤1) (hw : w≤1)
    (hHcarry : SevenColumn.carry h v=0)
    (hFcarry : SevenColumn.carry f z=0)
    (hIH : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i u)
    (hHG : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h v)
    (hGF : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g w) :
    i=1 ∨ i=2 ∨ i=4 ∨ i=9 := by
  by_cases hinine : i=9
  · exact Or.inr (Or.inr (Or.inr hinine))
  · have hi8 : i≤8 := by omega
    have hi1 : (i+1)%10=i+1 := Nat.mod_eq_of_lt (by omega)
    have hiu : (i+u)%10=i+u := Nat.mod_eq_of_lt (by omega)
    have hhvalue : h=2*i+1+u := by
      simp only [SevenColumn.lowDigit,hi1,hiu] at hIH
      omega
    have hh9 : h≤9 := by
      unfold SevenColumn.carry at hHcarry
      omega
    have hi4 : i≤4 := by omega
    have hinotthree : i≠3 := by
      intro hthree
      have hhvalue3 : h=7+u := by omega
      have hh1 : (h+1)%10=h+1 := Nat.mod_eq_of_lt (by omega)
      have hhv : (h+v)%10=h+v := by
        apply Nat.mod_eq_of_lt
        unfold SevenColumn.carry at hHcarry
        omega
      have hgvalue : g=2*h+1+v := by
        simp only [SevenColumn.lowDigit,hh1,hhv] at hHG
        omega
      have hg15 : 15≤g := by omega
      have hg18 : g≤18 := by omega
      have hgm1 : (g+1)%10=g+1-10 := by omega
      have hgmw : (g+w)%10=g+w-10 := by omega
      have hf11 : 11≤f := by
        simp only [SevenColumn.lowDigit,hgm1,hgmw] at hGF
        omega
      unfold SevenColumn.carry at hFcarry
      omega
    have hiCases : i=1 ∨ i=2 ∨ i=4 := by omega
    rcases hiCases with h1 | h2 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h4))

theorem ten_eighteen_low_successor_tenth_word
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
      DecimalDigits.carry G (L-10)=1)
    (hpositive : 1≤I 10) (hc7 : C 7=14) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    DecimalDigits.carry H (L-10)=0 ∧
    DecimalDigits.carry G (L-10)=1 ∧
    F 9=9 ∧ DecimalDigits.carry F (L-10)=0 ∧
    (I 10=1 ∨ I 10=2 ∨ I 10=4 ∨ I 10=9) := by
  have ports := history.previous_ports
  have base := ports.previous_remaining.previous.previous.1
  have h10L : 10<L := by
    have hR := history.ancestor_width
    have hRK := history.previous_head.previous_ancestor.width_step
    have hKS := ports.previous_incoming.width_qj
    have hSL := ports.previous_incoming.width_ji
    omega
  obtain ⟨_same,_hj8,_hj9,_hjl10,_hjr10,_hir10,hi10upper,hh9,hg9⟩ :=
    ten_eighteen_boundary_word R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n history hi7 incoming hi9
  obtain ⟨_hh7,hg7,_hf7,_he7,_ha7,_hp7,hc7formula⟩ := ports.ten_tail hi7
  have hGr8 := (eThreeNinthFolded% reverse_frame) G L 8
    base.admissible_G (by omega)
  simp only [Nat.reduceAdd] at hGr8
  rw [hg8,hgr9] at hGr8
  have hgr8 : DecimalDigits.carry G (L-8)=1 := by
    simpa only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] using hGr8.symm
  have hfr8 : DecimalDigits.carry F (L-8)=0 := by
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
  have hfr9 : DecimalDigits.carry F (L-9)=0 := by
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
  have hf9upper : F 9≤9 := by
    unfold SevenColumn.carry at hFr9
    omega
  have hports : DecimalDigits.carry H (L-10)=0 ∧
      DecimalDigits.carry G (L-10)=1 ∧ F 9=9 := by
    rcases nonzero with hh | hg <;> omega
  obtain ⟨hhr10,hgr10,hf9⟩ := hports
  have hfr10 : DecimalDigits.carry F (L-10)=0 := by
    rw [hf9] at hFr9
    unfold SevenColumn.carry at hFr9
    omega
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
    rw [hg9,hhr10]
    omega
  have hir11 := (eThreeNinthFolded% port_bit) I L 11 base.admissible_I
  have hhr11 := (eThreeNinthFolded% port_bit) H L 11 base.admissible_H
  have hgr11 := (eThreeNinthFolded% port_bit) G L 11 base.admissible_G
  have hHr10 := (eThreeNinthFolded% reverse_frame) H L 10
    base.admissible_H h10L
  have hFr10 := (eThreeNinthFolded% reverse_frame) F L 10
    base.admissible_F h10L
  simp only [Nat.reduceAdd] at hHr10 hFr10
  rw [hhr10] at hHr10
  rw [hfr10] at hFr10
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
  have casesI := three_nongrowing_low_reverse_cases
    (I 10) (H 10) (G 10) (F 10)
    (DecimalDigits.carry I (L-11)) (DecimalDigits.carry H (L-11))
    (DecimalDigits.carry G (L-11)) (DecimalDigits.carry F (L-11))
    hpositive hi10upper (by omega) (by omega) (by omega)
    hHr10 hFr10 hIH10 hHG10 hGF10
  exact ⟨history,hhr10,hgr10,hf9,hfr10,casesI⟩

theorem actual_ten_eighteen_low_successor_tenth
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    DecimalDigits.carry (columnSum h L) (L-10)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-10)=1 ∧
    columnSum f L 9=9 ∧ DecimalDigits.carry (columnSum f L) (L-10)=0 ∧
    (columnSum i L 10=1 ∨ columnSum i L 10=2 ∨
      columnSum i L 10=4 ∨ columnSum i L 10=9) := by
  have saved := history
  obtain ⟨_old,_hi8,_hir9,_hh8,_hhr9,hg8,hgr9,_tail⟩ :=
    actual_ten_terminal_eight_next t tI L N M V K0 W0 v i h g f e a p c s
      history hi7 hs5
  have nonzero := (actual_ten_terminal_eight_eighteen_reverse_restriction
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2 hi9
  have hpositive := (actual_ten_terminal_eight_eighteen_tenth_bounds
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2 hi9
  have incomingHistory := (refine_ten_terminal_eight_incoming_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,_hmapj,_hmapq,
    _hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,
    _hgrowr,_head,_guard,ninth,incoming⟩ := incomingHistory.2
  have result := ten_eighteen_low_successor_tenth_word R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n ninth hi7 incoming hi9 hg8 hgr9
    nonzero hpositive.1 hc7
  exact ⟨saved,result.2⟩

theorem actual_ten_eighteen_original_next_tenth
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum s W0 6=5 ∧
    ((columnSum c V 7=15 ∧ columnSum c V 8=10 ∧
      6≤columnSum c V 9 ∧ columnSum c V 9≤10 ∧ columnSum s W0 7=7) ∨
     (columnSum c V 7=14 ∧ columnSum c V 8=17 ∧ columnSum c V 9=2 ∧
      columnSum s W0 7=2 ∧ columnSum s W0 8=4 ∧
      DecimalDigits.carry (columnSum h L) (L-10)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-10)=1 ∧
      columnSum f L 9=9 ∧ DecimalDigits.carry (columnSum f L) (L-10)=0 ∧
      (columnSum i L 10=1 ∨ columnSum i L 10=2 ∨
        columnSum i L 10=4 ∨ columnSum i L 10=9))) := by
  obtain ⟨_saved,hs6,alternatives⟩ := actual_ten_eighteen_original_next
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9
  refine ⟨history,hs6,?_⟩
  rcases alternatives with high | low
  · exact Or.inl high
  · have refined := (actual_ten_eighteen_low_successor_tenth
      t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 low.1).2
    exact Or.inr ⟨low.1,low.2.1,low.2.2.1,low.2.2.2.1,low.2.2.2.2,refined⟩

#print axioms ten_eighteen_low_successor_tenth_word
#print axioms actual_ten_eighteen_low_successor_tenth
#print axioms actual_ten_eighteen_original_next_tenth
end Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth
