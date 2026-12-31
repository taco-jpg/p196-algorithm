import P196.Actual196FirstGrowingFifteenETwoTenthCoupling
import P196.Actual196FirstGrowingFifteenETwoHeadTailOriginal

/-!
The same previously selected actual r/q/j/i witnesses gain the tenth-column
constraints. The complete original tuple and every unselected arm remain.
-/
namespace Actual196FirstGrowingFifteenETwoTenthOriginal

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
open Actual196FirstGrowingFifteenETwoOriginalAttachment
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenETwoHeadMiddle
open Actual196FirstGrowingFifteenETwoHeadTail

open Actual196FirstGrowingFifteenETwoHeadTailOriginal
open Actual196FirstGrowingFifteenETwoTenthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure FifteenETwoTenthBranch
    (ti L N M V : Nat) (i h g f e a p c : Nat → Nat) : Prop where
  previous : FifteenETwoHeadTailBranch ti L N M V i h g f e a p c
  earlier : ∃ j S q K a0 b0 c0 d0 e0 f0 g0 h0,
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
      a0 b0 c0 d0 e0 f0 g0 h0 ∧
    FifteenHeadEighteenActualExtension ((ti-1)-1) K S L q j i
      a0 b0 c0 d0 e0 f0 g0 h0 ∧
    ∃ r R x y z v0 w n,
      Canonical (orbit 196 (((ti-1)-1)-1)) r R ∧
      9≤R ∧ ((ti-1)-1)-1<(ti-1)-1 ∧
      R+1=K ∧ nextWidth (columnSum r R) R=K ∧
      (∀ k, k<K → nextColumns (columnSum r R) R k=columnSum q K k) ∧
      DecimalDigits.carry (columnSum r R) R=1 ∧
      FifteenETwoHeadTailFrame R K S L N M V
        (columnSum r R) (columnSum q K) (columnSum j S)
        (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
        a0 b0 c0 d0 e0 f0 g0 h0 x y z v0 w n ∧
      (c0=0 → d0=0 → w=0 → y+v0=1) ∧
      FifteenETwoTenthFrame R K S L N M V
        (columnSum r R) (columnSum q K) (columnSum j S)
        (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
        a0 b0 c0 d0 e0 f0 g0 h0 x y z v0 w n

theorem refine_fifteen_e_two_tenth_branch
    (ti L N M V : Nat) (i h g f e a p c : Nat → Nat)
    (history : FifteenETwoHeadTailBranch ti L N M V i h g f e a p c) :
    FifteenETwoTenthBranch ti L N M V i h g f e a p c := by
  obtain ⟨j,S,q,K,a0,b0,c0,d0,e0,f0,g0,h0,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgj,hgq,sameE,hext,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,hgr,tail,hguard⟩ := history.earlier
  have hnew := refine_fifteen_e_two_tenth R K S L N M V
    (columnSum r R) (columnSum q K) (columnSum j S)
    (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    a0 b0 c0 d0 e0 f0 g0 h0 x y z v0 w n tail
  exact {
    previous := history
    earlier := ⟨j,S,q,K,a0,b0,c0,d0,e0,f0,g0,h0,
      hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgj,hgq,sameE,hext,
      r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,hgr,tail,hguard,hnew⟩ }

def FirstGrowingFifteenETwoTenthHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingFifteenETwoHeadTailHistory t L N M V v e a p c ∧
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
      FifteenETwoBranchAttachment (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoHeadTailBranch (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoTenthBranch (t-3-1) L N M V i h g f e a p c)

theorem refine_first_growing_fifteen_e_two_tenth
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenETwoHeadTailHistory t L N M V v e a p c) :
    FirstGrowingFifteenETwoTenthHistory t L N M V v e a p c := by
  have saved := history
  obtain ⟨_old,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hincoming,hE,hHead⟩ := history
  refine ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hincoming,hE,hHead,?_⟩
  intro hi15 he2
  exact refine_fifteen_e_two_tenth_branch (t-3-1) L N M V
    i h g f e a p c (hHead hi15 he2)

theorem refine_first_growing_fifteen_e_two_tenth_from_original
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenAttachedHistory t L N M V v e a p c) :
    FirstGrowingFifteenETwoTenthHistory t L N M V v e a p c :=
  refine_first_growing_fifteen_e_two_tenth t L N M V v e a p c
    (refine_first_growing_fifteen_e_two_head_tail_from_original t L N M V v e a p c history)

theorem first_growing_fifteen_e_two_tenth_preserves
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenETwoTenthHistory t L N M V v e a p c) :
    FirstGrowingFifteenETwoHeadTailHistory t L N M V v e a p c :=
  history.1

theorem fifteen_e_two_tenth_branch_preserves
    (ti L N M V : Nat) (i h g f e a p c : Nat → Nat)
    (history : FifteenETwoTenthBranch ti L N M V i h g f e a p c) :
    FifteenETwoHeadTailBranch ti L N M V i h g f e a p c :=
  history.previous

theorem fifteen_e_two_head_tail_branch_impossible
    (ti L N M V : Nat) (i h g f e a p c : Nat → Nat)
    (history : FifteenETwoHeadTailBranch ti L N M V i h g f e a p c) : False := by
  obtain ⟨j,S,q,K,a0,b0,c0,d0,e0,f0,g0,h0,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,_hmapj,_hmapq,
    _hgj,_hgq,_sameE,_hext,r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,
    _hmapr,_hgr,tail,_hguard⟩ := history.earlier
  exact fifteen_e_two_head_tail_impossible R K S L N M V
    (columnSum r R) (columnSum q K) (columnSum j S)
    (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    a0 b0 c0 d0 e0 f0 g0 h0 x y z v0 w n tail

def FirstGrowingFifteenETwoExcludedHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingFifteenETwoTenthHistory t L N M V v e a p c ∧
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
      FifteenETwoBranchAttachment (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoHeadTailBranch (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoTenthBranch (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6≠2)

theorem refine_first_growing_fifteen_e_two_exclusion
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenETwoTenthHistory t L N M V v e a p c) :
    FirstGrowingFifteenETwoExcludedHistory t L N M V v e a p c := by
  have saved := history
  obtain ⟨_old,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hincoming,hE,hHead,hTenth⟩ := history
  refine ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hincoming,hE,hHead,hTenth,?_⟩
  intro hi15 he2
  exact fifteen_e_two_head_tail_branch_impossible (t-3-1) L N M V
    i h g f e a p c (hHead hi15 he2)

theorem refine_first_growing_fifteen_e_two_exclusion_from_original
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenAttachedHistory t L N M V v e a p c) :
    FirstGrowingFifteenETwoExcludedHistory t L N M V v e a p c :=
  refine_first_growing_fifteen_e_two_exclusion t L N M V v e a p c
    (refine_first_growing_fifteen_e_two_tenth_from_original t L N M V v e a p c history)

theorem first_growing_fifteen_e_two_exclusion_preserves
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenETwoExcludedHistory t L N M V v e a p c) :
    FirstGrowingFifteenETwoTenthHistory t L N M V v e a p c :=
  history.1

#print axioms refine_fifteen_e_two_tenth_branch
#print axioms refine_first_growing_fifteen_e_two_tenth
#print axioms refine_first_growing_fifteen_e_two_tenth_from_original
#print axioms first_growing_fifteen_e_two_tenth_preserves
#print axioms fifteen_e_two_tenth_branch_preserves
#print axioms fifteen_e_two_head_tail_branch_impossible
#print axioms refine_first_growing_fifteen_e_two_exclusion
#print axioms refine_first_growing_fifteen_e_two_exclusion_from_original
#print axioms first_growing_fifteen_e_two_exclusion_preserves

end Actual196FirstGrowingFifteenETwoTenthOriginal
