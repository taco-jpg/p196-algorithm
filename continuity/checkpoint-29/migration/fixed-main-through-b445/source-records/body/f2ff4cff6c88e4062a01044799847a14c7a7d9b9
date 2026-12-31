import P196.Actual196FirstGrowingFifteenOriginalAttachment
import P196.Actual196FirstGrowingFifteenETwoCoupling

/-!
Retain the full original first-growing reduction and its SAME f/g/h/i tuple.
Only the selected I6=15 and E6=2 branch gains its exact next-column frame,
using the already attached SAME actual j/q witnesses. Every other branch
and all original time, width, mode and map fields remain in the record.
The original four-step tuple and case list are attributed exact reuse.
-/
namespace Actual196FirstGrowingFifteenETwoOriginalAttachment

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenETwoCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FifteenETwoBranchAttachment
    (ti L N M V : Nat) (i h g f e a p c : Nat → Nat) : Prop :=
  ∃ j S q K a0 b0 c0 d0 e0 f0 g0 h0,
    Canonical (orbit 196 (ti-1)) j S ∧
    Canonical (orbit 196 ((ti-1)-1)) q K ∧
    14≤S ∧ 13≤K ∧ ti-1<ti ∧ (ti-1)-1<ti-1 ∧
    S+1=L ∧ K+1=S ∧
    nextWidth (columnSum j S) S=L ∧
    nextWidth (columnSum q K) K=S ∧
    (∀ k, k<L → nextColumns (columnSum j S) S k=columnSum i L k) ∧
    (∀ k, k<S → nextColumns (columnSum q K) K k=columnSum j S k) ∧
    DecimalDigits.carry (columnSum j S) S=1 ∧
    DecimalDigits.carry (columnSum q K) K=1 ∧
    FifteenETwoSameHistoryFrame K S L N M V
      (columnSum q K) (columnSum j S)
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      a0 b0 c0 d0 e0 f0 g0 h0

def FirstGrowingFifteenETwoHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingFifteenAttachedHistory t L N M V v e a p c ∧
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
    ((v=0 ∧ columnSum i L 6=15 ∧
        9≤columnSum i L 7 ∧ columnSum i L 7≤14) ∨
     (v=0 ∧ columnSum i L 6=16 ∧ columnSum i L 7=9) ∨
     (v=1 ∧ columnSum i L 6=16 ∧ 9≤columnSum i L 7) ∨
     (v=1 ∧ columnSum i L 6=17 ∧
       (columnSum i L 7=8 ∨ columnSum i L 7=9 ∨ 14≤columnSum i L 7))) ∧
    (columnSum i L 6=15 → FifteenIncomingHistory (t-3-1) L i) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoBranchAttachment (t-3-1) L N M V i h g f e a p c)

theorem refine_first_growing_fifteen_e_two_original
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenAttachedHistory t L N M V v e a p c) :
    FirstGrowingFifteenETwoHistory t L N M V v e a p c := by
  have saved := history
  obtain ⟨_old,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hincoming⟩ := history
  refine ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hincoming,?_⟩
  intro hi15 he2
  have hv0 : v=0 := by
    rcases hcases with hcase | hcase | hcase | hcase
    · exact hcase.1
    · have hbad : 15=16 := hi15.symm.trans hcase.2.1
      cases hbad
    · have hbad : 15=16 := hi15.symm.trans hcase.2.1
      cases hbad
    · have hbad : 15=17 := hi15.symm.trans hcase.2.1
      cases hbad
  have chain : FirstGrowingEighthFrame L N M V 0
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) := by
    simpa only [hv0] using restriction.1
  have incoming := hincoming hi15
  obtain ⟨_unique,_hiact,_hL15,_hiprefix,_hi6,_hi7lo,_hi7hi,
    j,S,q,K,a0,b0,c0,d0,e0,f0,g0,h0,
    hj,hq,hS14,hK13,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgj,hgq,frame⟩ :=
    incoming
  have current := refine_fifteen_e_two_same_history K S L N M V
    (columnSum q K) (columnSum j S)
    (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    a0 b0 c0 d0 e0 f0 g0 h0 chain frame he2
  exact ⟨j,S,q,K,a0,b0,c0,d0,e0,f0,g0,h0,
    hj,hq,hS14,hK13,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgj,hgq,current⟩

theorem first_growing_fifteen_e_two_preserves_original
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenETwoHistory t L N M V v e a p c) :
    FirstGrowingFifteenAttachedHistory t L N M V v e a p c :=
  history.1

theorem fifteen_e_two_branch_columns
    (ti L N M V : Nat) (i h g f e a p c : Nat → Nat)
    (history : FifteenETwoBranchAttachment ti L N M V i h g f e a p c) :
    columnSum i L 7=10 ∧ columnSum i L 8=7 ∧
    columnSum e L 7=9 ∧ 14≤columnSum e L 8 ∧ columnSum e L 8≤16 := by
  obtain ⟨_j,_S,_q,_K,_a0,_b0,_c0,_d0,_e0,_f0,_g0,_h0,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnj,_hnq,
    _hmapj,_hmapq,_hgj,_hgq,current⟩ := history
  exact ⟨current.i_seven,current.i_eight,current.e_seven,
    current.e_eight_lower,current.e_eight_upper⟩

#print axioms refine_first_growing_fifteen_e_two_original
#print axioms first_growing_fifteen_e_two_preserves_original
#print axioms fifteen_e_two_branch_columns

end Actual196FirstGrowingFifteenETwoOriginalAttachment
