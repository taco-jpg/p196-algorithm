import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling
import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamActual

/-!
The complete earlier actual record and its literal J/Q/R witnesses remain.
Only the selected consecutive-nine arm receives the next correlated frame.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeEightActual
open Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
open Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor
open Actual196FirstGrowingFifteenEThreeEightFollowingActual
open Actual196FirstGrowingFifteenEThreeEightNineExclusionActual
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FifteenEThreeTwelveFiveNineContinuationActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeTwelveFiveDownstreamActualHistory t tI L N M V K0 W0 v
    i h g f e a p c s ∧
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
      ba bb bc bd be bf bg bh ∧
    ∃ r R x y z v0 w n,
      Canonical (orbit 196 (((tI-1)-1)-1)) r R ∧ 12≤R ∧
      ((tI-1)-1)-1<(tI-1)-1 ∧
      R+1=K ∧ nextWidth (columnSum r R) R=K ∧
      (∀ k, k<K → nextColumns (columnSum r R) R k=columnSum q K k) ∧
      DecimalDigits.carry (columnSum r R) R=1 ∧
      FifteenHeadEighteenNextFrame R K S L
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        ba bb bc bd be bf bg bh x y z v0 w n ∧
      (bc=0 → bd=0 → w=0 → y+v0=1) ∧
      FifteenEThreeNinthFrame R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n ∧
      (columnSum i L 7=11 → columnSum i L 8=8 →
        FifteenEThreeEightFollowingFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n) ∧
      (columnSum i L 7=11 → columnSum i L 8=8 → columnSum c V 8=9 →
        columnSum i L 9=9 ∧ columnSum h L 9=9 ∧ columnSum g L 9=0 ∧
        columnSum f L 9=1 ∧ columnSum e L 9=4 ∧ columnSum a N 9=14 ∧
        columnSum p M 9=11 ∧ columnSum c V 9=9 ∧
        DecimalDigits.carry (columnSum g L) (L-10)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-10)=1) ∧
      (columnSum i L 7=11 → columnSum i L 8=8 →
        FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n) ∧
      (columnSum i L 7=11 → columnSum i L 8=8 → columnSum i L 9=5 →
        DecimalDigits.carry (columnSum i L) (L-10)=1 →
        FifteenEThreeTwelveFiveEleventhFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n) ∧
      (columnSum i L 7=11 → columnSum i L 8=8 → columnSum i L 9=5 →
        DecimalDigits.carry (columnSum i L) (L-10)=1 →
        FifteenEThreeTwelveFiveDownstreamFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n) ∧
      (columnSum i L 7=11 → columnSum i L 8=8 → columnSum i L 9=5 →
        DecimalDigits.carry (columnSum i L) (L-10)=1 →
        columnSum c V 9=9 → columnSum c V 11=9 →
        FifteenEThreeTwelveFiveNineContinuationFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n)

theorem refine_fifteen_e_three_twelve_five_nine_continuation_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFiveDownstreamActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelveFiveNineContinuationActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    frame,extension,ports,r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,hguard,ninth,following,hnext,incoming,eleventh,downstream⟩ := history.2
  refine ⟨saved,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    frame,extension,ports,r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,hguard,ninth,following,hnext,incoming,eleventh,downstream,?_⟩
  intro hi7 hi8 hi5 hir1 hc9 hc11
  exact fifteen_e_three_twelve_five_consecutive_nine R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n
    (downstream hi7 hi8 hi5 hir1) hc9 hc11

theorem fifteen_e_three_twelve_five_nine_continuation_actual_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFiveNineContinuationActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s) :
    FifteenEThreeTwelveFiveDownstreamActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  history.1

#print axioms refine_fifteen_e_three_twelve_five_nine_continuation_actual
#print axioms fifteen_e_three_twelve_five_nine_continuation_actual_preserves
end Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual
