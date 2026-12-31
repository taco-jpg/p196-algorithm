import P196.Actual196FirstGrowingFifteenEThreePortsCoupling
import P196.Actual196FirstGrowingFifteenRemainingActual
import P196.Actual196FirstGrowingFifteenHeadEighteenIncoming

/-!
Use the SAME actual fifth-successor input to eliminate two reverse-port
choices, then extend the already retained incoming J/q witnesses.
All original actual records, both incoming maps and the head18 extension
are preserved. The fifth-successor input is conditional and is not created.
-/
namespace Actual196FirstGrowingFifteenEThreePortsActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenRemainingActual
open Actual196FirstGrowingFifteenEThreePortsCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem bit_cases (n : Nat) (hn : n<2) : n=0 ∨ n=1 := by
  omega

theorem fifteen_e_three_actual_reverse_cases
    (t L N M V K W v : Nat) (e a p c s I H G F : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (hs : FifteenRemainingTerminalFrame L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (original : OriginalFifthActualSuccessorHistory t K W s) :
    columnSum e L 6=3 ∧
      ((I 7=10 ∧ DecimalDigits.carry I (L-8)=1) ∨
       (I 7=11 ∧ DecimalDigits.carry I (L-8)=0)) := by
  obtain ⟨he3,hivalues⟩ := fifteen_remaining_actual_cases
    t L N M V K W v e a p c s I H G F actual hs.previous original
  have hbad : ((I 7=10 ∧ DecimalDigits.carry I (L-8)=0) ∨
      (I 7=11 ∧ DecimalDigits.carry I (L-8)=1)) → False := by
    intro hselected
    have hc := fifteen_e_three_selected_reverse_terminal L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      hs he3 hselected
    exact terminal_cases_actual_fifth_successor_impossible
      t L N M V K W v e a p c s actual original
      hs.previous.sixth.original_v_zero (Or.inl hc)
  have hbit := bit_cases (DecimalDigits.carry I (L-8))
    ((eThreeFolded% port_bit) I L 8 hs.previous.previous.1.admissible_I)
  refine ⟨he3,?_⟩
  rcases hivalues with hi10 | hi11
  · rcases hbit with hr0 | hr1
    · exact False.elim (hbad (Or.inl ⟨hi10,hr0⟩))
    · exact Or.inl ⟨hi10,hr1⟩
  · rcases hbit with hr0 | hr1
    · exact Or.inr ⟨hi11,hr0⟩
    · exact False.elim (hbad (Or.inr ⟨hi11,hr1⟩))

def FifteenEThreeActualIncomingHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FirstGrowingActualFrame t L N M V v e a p c ∧
  OriginalFifthActualSuccessorHistory t K0 W0 s ∧
  FifteenIncomingHistory tI L i ∧
  ∃ j S q K ba bb bc bd be bf bg bh,
    Canonical (orbit 196 (tI-1)) j S ∧
    Canonical (orbit 196 ((tI-1)-1)) q K ∧
    14≤S ∧ 13≤K ∧ tI-1<tI ∧ (tI-1)-1<tI-1 ∧
    S+1=L ∧ K+1=S ∧
    nextWidth (columnSum j S) S=L ∧
    nextWidth (columnSum q K) K=S ∧
    (∀ k, k<L → nextColumns (columnSum j S) S k=columnSum i L k) ∧
    (∀ k, k<S → nextColumns (columnSum q K) K k=columnSum j S k) ∧
    DecimalDigits.carry (columnSum j S) S=1 ∧
    DecimalDigits.carry (columnSum q K) K=1 ∧
    FifteenTwoGrowingFrame K S L
      (columnSum q K) (columnSum j S) (columnSum i L) ba bb bc bd be bf bg bh ∧
    FifteenHeadEighteenActualExtension ((tI-1)-1) K S L
      q j i ba bb bc bd be bf bg bh ∧
    FifteenEThreePortsFrame K S L N M V v
      (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh

theorem refine_fifteen_e_three_actual_incoming
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (hs : FifteenRemainingTerminalFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (incoming : FifteenIncomingHistory tI L i)
    (original : OriginalFifthActualSuccessorHistory t K0 W0 s) :
    FifteenEThreeActualIncomingHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  have saved := incoming
  obtain ⟨he3,hcases⟩ := fifteen_e_three_actual_reverse_cases
    t L N M V K0 W0 v e a p c s
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      actual hs original
  have extended := refine_fifteen_head_eighteen_incoming_history tI L i incoming
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,hj,hq,hS,hK,hagej,hageq,
    hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,hi,ext⟩ := extended.earlier
  have ports := refine_fifteen_e_three_ports K S L N M V v
    (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh hi hs he3 ext.original_e_zero ext.source_seven_upper hcases
  exact ⟨actual,original,saved,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    hi,ext,ports⟩

theorem fifteen_e_three_actual_incoming_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeActualIncomingHistory t tI L N M V K0 W0 v i h g f e a p c s) :
    FirstGrowingActualFrame t L N M V v e a p c ∧
      OriginalFifthActualSuccessorHistory t K0 W0 s ∧ FifteenIncomingHistory tI L i :=
  ⟨history.1,history.2.1,history.2.2.1⟩

#print axioms fifteen_e_three_actual_reverse_cases
#print axioms refine_fifteen_e_three_actual_incoming
#print axioms fifteen_e_three_actual_incoming_preserves

end Actual196FirstGrowingFifteenEThreePortsActual
