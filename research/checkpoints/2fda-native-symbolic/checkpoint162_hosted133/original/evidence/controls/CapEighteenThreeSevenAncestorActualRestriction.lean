import P196.CapI18LowOneEighteenThreeSevenAncestor
import P196.Actual196FirstGrowingFifteenEThreeNinthActual

/-!
Apply the exact actual [18,3,7,5,1,9] obstruction to the SAME stored r.
The complete NinthActual history and every old witness/map/port remain.
Only the c=0,d=1 ancestor arm gains 1<=x+y+z; fourth14 and all other
head alternatives remain. No new age, width, or entrance is assumed.
The old record layout and witness transport receive zero arithmetic credit.
-/
namespace CapEighteenThreeSevenAncestorActualRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling

open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196FirstGrowingFifteenEThreeNinthActual
open CapI18LowOneEighteenThreeSevenAncestor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_head_zero_one_ancestor_nonzero
    (t R K c d x y z v0 w n : Nat) (r q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (head : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v0 w n)
    (hc : c=0) (hd : d=1) : 1≤x+y+z := by
  apply Classical.byContradiction
  intro hsmall
  have hx : x=0 := by omega
  have hy : y=0 := by omega
  have hz : z=0 := by omega
  rcases head.alternatives with h00 | h01 | h10
  · have hd0 := h00.2.1
    omega
  · have hp := h01.2.2.1
    have hp' : wordPrefix (columnSum r R) 6=[18,3,7,5,1,9] := by
      simpa only [hx,hy,hz,Nat.mul_zero,Nat.add_zero] using hp
    exact actual_eighteen_three_seven_five_one_nine_impossible t R r
      head.source_width hr hp'
  · have hc1 := h10.1
    omega

def FifteenNinthAncestorRestrictedActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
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
      (bc=0 → bd=1 → 1≤x+y+z)

theorem refine_fifteen_ninth_actual_ancestor_restriction
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenNinthAncestorRestrictedActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,hgrowr,head,hguard,ninth⟩ :=
    history.2
  have hnonzero : bc=0 → bd=1 → 1≤x+y+z := by
    intro hc hd
    exact actual_head_zero_one_ancestor_nonzero (((tI-1)-1)-1)
      R K bc bd x y z v0 w n r (columnSum q K)
      hr head.previous_ancestor hc hd
  exact ⟨saved,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,hgrowr,head,hguard,ninth,
    hnonzero⟩

theorem fifteen_ninth_actual_ancestor_restriction_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenNinthAncestorRestrictedActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s :=
  history.1

#print axioms actual_head_zero_one_ancestor_nonzero
#print axioms refine_fifteen_ninth_actual_ancestor_restriction
#print axioms fifteen_ninth_actual_ancestor_restriction_preserves

end CapEighteenThreeSevenAncestorActualRestriction
