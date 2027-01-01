import P196.Actual196FirstGrowingFifteenSelectedSeventhAncestor
import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual

/-!
The complete accepted actual history and its literal J/Q/R tuple are retained.
The selected head-eighteen branch receives four actual predecessors with
full maps, exact modes, explicit strict ages, and every residual case.
-/
namespace Actual196FirstGrowingFifteenSelectedSeventhActual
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
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual
open Actual196FirstGrowingFifteenSelectedSeventhAncestor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem selected_seventh_prefix
    (R K S L : Nat) (r q j i : Nat → Nat)
    (ba bb bc bd be bf bg bh x y z v0 w n : Nat)
    (head : FifteenHeadEighteenNextFrame R K S L r q j i
      ba bb bc bd be bf bg bh x y z v0 w n)
    (hc : bc=1) (hd : bd=0) (hx : x=0) (hy : y=0) :
    wordPrefix r 7=[18,3,7,5,9,12,2+9*n] := by
  have _selected_parameters : bc=1 ∧ bd=0 ∧ x=0 ∧ y=0 :=
    ⟨hc,hd,hx,hy⟩
  have hp : wordPrefix r 6=[18,3,7,5,9,12] := by
    rcases head.previous_ancestor.alternatives with h00|h01|h10
    · have hzero : bc=0 := h00.1
      omega
    · have hzero : bc=0 := h01.1
      omega
    · simpa only [hx,hy,Nat.mul_zero,Nat.add_zero] using h10.2.2.1
  have h6 : r 6=2+9*n := by
    rcases head.ancestor_alternatives with h00|h01|h10
    · have hzero : bc=0 := h00.1
      omega
    · have hzero : bc=0 := h01.1
      omega
    · exact h10.2.2.1
  have h0 : r 0=18 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : r 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : r 2=7 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 : r 3=5 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 : r 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 : r 5=12 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  change [r 0,r 1,r 2,r 3,r 4,r 5,r 6]=[18,3,7,5,9,12,2+9*n]
  rw [h0,h1,h2,h3,h4,h5,h6]

def FifteenSelectedSeventhActualHistory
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
          ba bb bc bd be bf bg bh x y z v0 w n) ∧
      (bc=1 → bd=0 → x=0 → y=0 →
        SelectedSeventhActualAncestors (((tI-1)-1)-1) R n r)

theorem refine_fifteen_selected_seventh_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFiveNineContinuationActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s) :
    FifteenEThreeTwelveFiveNineContinuationActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenSelectedSeventhActualHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  have saved := history
  have previous := history.1
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    frame,extension,ports,r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,hguard,ninth,following,hnext,incoming,eleventh,downstream,
    continuation⟩ := history.2
  refine ⟨saved,previous,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    frame,extension,ports,r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,hguard,ninth,following,hnext,incoming,eleventh,downstream,
    continuation,?_⟩
  intro hc hd hx hy
  have hp := selected_seventh_prefix R K S L
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    ba bb bc bd be bf bg bh x y z v0 w n head hc hd hx hy
  exact actual_selected_seventh_ancestors (((tI-1)-1)-1) R n r
    (Nat.le_trans (by decide : 7≤12) hR) head.previous_ancestor.n_bit hr hp

end Actual196FirstGrowingFifteenSelectedSeventhActual

#print axioms Actual196FirstGrowingFifteenSelectedSeventhActual.refine_fifteen_selected_seventh_actual
