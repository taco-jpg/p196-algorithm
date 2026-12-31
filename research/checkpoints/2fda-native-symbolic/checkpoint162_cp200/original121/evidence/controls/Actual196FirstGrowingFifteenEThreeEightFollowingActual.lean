import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor
import P196.Actual196FirstGrowingFifteenEThreeEightActual

/-!
The complete actual I/J/q/r tuple is retained literally. Conditional next
columns use the SAME old canonical C identification and original successor
maps. Both selected C8 alternatives remain; no new actual entrance is added.
-/
namespace Actual196FirstGrowingFifteenEThreeEightFollowingActual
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeFollowingActualPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor
    (`Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor ++ n.getId)))

def FifteenEThreeEightFollowingActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeEightActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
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
        DecimalDigits.carry (columnSum f L) (L-10)=1)

theorem refine_fifteen_e_three_eight_following_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightFollowingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    frame,extension,ports,r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,hguard,ninth⟩ := history.1.1.2
  have following :
      columnSum i L 7=11 → columnSum i L 8=8 →
        FifteenEThreeEightFollowingFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n := by
    intro hi7 hi8
    have hc : columnSum c V 8=9 ∨ columnSum c V 8=12 := by
      rcases history.2.2.2 hi7 hi8 with hnine | htwelve
      · exact Or.inl hnine
      · exact Or.inr htwelve.1
    exact fifteen_e_three_eight_following_frame
      R K S L N M V v (columnSum r R) (columnSum q K) (columnSum j S)
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n ninth hi7 hi8 hc
  refine ⟨saved,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    frame,extension,ports,r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,hguard,ninth,following,?_⟩
  intro hi7 hi8 hc8
  have fields := following hi7 hi8
  obtain ⟨_h9K,_h9S,_h9L,_h9N,_h9M,h9V⟩ := fields.following_widths
  have h6V : 6<V := Nat.lt_trans (by decide : 6<9) h9V
  have h7V : 7<V := Nat.lt_trans (by decide : 7<9) h9V
  have h8V : 8<V := Nat.lt_trans (by decide : 8<9) h9V
  obtain ⟨hFshape,_hflo,_hfhi,_helo,_hehi,hFE,hEA,hAP,hPC,hclo,hchi⟩ :=
    fields.nine_following hc8
  obtain ⟨_hs,terminal,b0,d0,r0,_hc,_hb,_hd,_hr,hcolumns,successors⟩ := history.2.2.1
  have hc6 : columnSum terminal V 6=9 :=
    (hcolumns 6 h6V).trans fields.previous_eighth.c_six
  have hc7 : columnSum terminal V 7=9 :=
    (hcolumns 7 h7V).trans fields.previous_eighth.c_seven
  have hc8' : columnSum terminal V 8=9 := (hcolumns 8 h8V).trans hc8
  have hc9lo : 9≤columnSum terminal V 9 := by
    rw [hcolumns 9 h9V]
    exact hclo
  have hc9hi : columnSum terminal V 9≤11 := by
    rw [hcolumns 9 h9V]
    exact hchi
  have hc9terminal := original_nine_nine_nine_following V W0
    (columnSum terminal V) (columnSum b0 V) (columnSum d0 V)
    (columnSum r0 V) (columnSum s W0) successors h9V hc6 hc7 hc8' hc9lo hc9hi
  have hc9 : columnSum c V 9=9 := (hcolumns 9 h9V).symm.trans hc9terminal
  obtain ⟨hf9,he9,ha9,hp9,hgb10,hfb10⟩ :=
    (eThreeFollowingActualPrior% nine_terminal_values)
      (columnSum f L 9) (columnSum e L 9) (columnSum a N 9)
      (columnSum p M 9) (columnSum c V 9)
      (DecimalDigits.carry (columnSum g L) (L-10))
      (DecimalDigits.carry (columnSum f L) (L-10))
      hFshape hFE hEA hAP hPC hc9
  rcases fields.following_cases with hnine | htwelve
  · obtain ⟨_hc8,_hp8,_ha8,_he8,_hf8,_hib,_hhb,_hgb,_hfb,_heb,
      hi9,_hir,hh9,_hhr,hg9⟩ := hnine
    exact ⟨hi9,hh9,hg9,hf9,he9,ha9,hp9,hc9,hgb10,hfb10⟩
  · have hbad : (9:Nat)=12 := hc8.symm.trans htwelve.1
    cases hbad

theorem fifteen_e_three_eight_following_actual_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeEightFollowingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeEightActualHistory t tI L N M V K0 W0 v i h g f e a p c s :=
  history.1

#print axioms refine_fifteen_e_three_eight_following_actual
#print axioms fifteen_e_three_eight_following_actual_preserves

end Actual196FirstGrowingFifteenEThreeEightFollowingActual
