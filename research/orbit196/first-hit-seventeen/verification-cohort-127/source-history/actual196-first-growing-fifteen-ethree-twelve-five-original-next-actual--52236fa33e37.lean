import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling
import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamActual

/-!
Retain the complete original actual history and its literal J/Q/R tuple.
The existing SAME-C bridge supplies the original successor witnesses once.
The selected upper-reverse I9=5 arm receives correlated next R/S columns.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual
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
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamScalar
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextScalar
open Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FiveOriginalTailActualFrame
    (t V W : Nat) (c s : Nat → Nat) : Prop :=
  Canonical (orbit 196 (t+7)) s W ∧
  ∃ terminal b d r,
    Canonical (orbit 196 (t+3)) terminal V ∧
    Canonical (orbit 196 (t+4)) b V ∧
    Canonical (orbit 196 (t+5)) d V ∧
    Canonical (orbit 196 (t+6)) r V ∧
    (∀ k, k<V → columnSum terminal V k=columnSum c V k) ∧
    OriginalJZeroSuccessorFrame V W
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W) ∧
    columnSum r V 5=3 ∧ columnSum r V 6=0 ∧ columnSum r V 7=0 ∧
    columnSum s W 6=3 ∧ columnSum s W 7=0 ∧
    FiveOriginalTailCases (columnSum c V 9) (columnSum c V 10)
      (columnSum r V 8) (columnSum r V 9)
      (columnSum s W 8) (columnSum s W 9)

theorem five_original_tail_actual_preserves_frame
    (t V W : Nat) (c s : Nat → Nat)
    (history : FiveOriginalTailActualFrame t V W c s) :
    SameCOriginalSuccessorFrame t V W c s := by
  obtain ⟨hs,terminal,b,d,r,hc,hb,hd,hr,hcolumns,frame,_rest⟩ := history
  exact ⟨hs,terminal,b,d,r,hc,hb,hd,hr,hcolumns,frame⟩

def FifteenEThreeTwelveFiveOriginalNextActualHistory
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
        FiveOriginalTailActualFrame t V W0 c s)

theorem refine_fifteen_e_three_twelve_five_original_next_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFiveDownstreamActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelveFiveOriginalNextActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have saved := history
  have oldEight : FifteenEThreeEightActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := history.1.1.1.1.1.1.1
  have oldTwelve : FifteenEThreeEightTwelveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := history.1.1.1.1.1
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    frame,extension,ports,r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,hguard,ninth,following,hnext,incoming,eleventh,downstream⟩ := history.2
  refine ⟨saved,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    frame,extension,ports,r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,hguard,ninth,following,hnext,incoming,eleventh,downstream,?_⟩
  intro hi7 hi8 hi5 hir1
  have selected := downstream hi7 hi8 hi5 hir1
  have eighth := (following hi7 hi8).previous_eighth
  have h12V := selected.previous.twelfth_widths.2.2.2.2.2
  have h10V : 10<V := Nat.lt_trans (by decide : 10<12) h12V
  have h6V : 6<V := Nat.lt_trans (by decide : 6<10) h10V
  have h7V : 7<V := Nat.lt_trans (by decide : 7<10) h10V
  have h8V : 8<V := Nat.lt_trans (by decide : 8<10) h10V
  have h9V : 9<V := Nat.lt_trans (by decide : 9<10) h10V
  obtain ⟨hc8,hs5,_hiBounds⟩ := oldTwelve.2 hi7 hi8
  obtain ⟨hs,terminal,b0,d0,r0,ht,hb,hd,hr0,hcolumns,successors⟩ :=
    oldEight.2.2.1
  have hc6t : columnSum terminal V 6=9 :=
    (hcolumns 6 h6V).trans eighth.c_six
  have hc7t : columnSum terminal V 7=9 :=
    (hcolumns 7 h7V).trans eighth.c_seven
  have hc8t : columnSum terminal V 8=12 :=
    (hcolumns 8 h8V).trans hc8
  have hcases :
      (columnSum terminal V 9=6 ∧
        (columnSum terminal V 10=11 ∨ columnSum terminal V 10=12)) ∨
      (columnSum terminal V 9=8 ∧ columnSum terminal V 10=16) ∨
      (columnSum terminal V 9=9 ∧ columnSum terminal V 10=9) := by
    rw [hcolumns 9 h9V,hcolumns 10 h10V]
    rcases selected.terminal_cases with hlow | hmid | hnine
    · exact Or.inl hlow
    · exact Or.inr (Or.inl hmid)
    · exact Or.inr (Or.inr ⟨hnine.1,hnine.2.1⟩)
  have hcarry := FoldedDecimal.carry_congr_upto
    (columnSum terminal V) (columnSum c V) V hcolumns
  have hnine : columnSum terminal V 9=9 →
      DecimalDigits.carry (columnSum terminal V) (V-9)=0 ∧
      DecimalDigits.carry (columnSum terminal V) (V-10)=0 ∧
      DecimalDigits.carry (columnSum terminal V) (V-11)=0 := by
    intro hn
    have hc9 : columnSum c V 9=9 := (hcolumns 9 h9V).symm.trans hn
    obtain ⟨_hp9,_hp10,_hc10,_hpl10,_hpb10,_hpb11,hcb9,hcb10,hcb11⟩ :=
      selected.nine_tail hc9
    exact ⟨(hcarry (V-9) (Nat.sub_le V 9)).trans hcb9,
      (hcarry (V-10) (Nat.sub_le V 10)).trans hcb10,
      (hcarry (V-11) (Nat.sub_le V 11)).trans hcb11⟩
  obtain ⟨_same,hr5,hr6,hr7,hs6,hs7,hout⟩ :=
    five_original_successor_next V W0
      (columnSum terminal V) (columnSum b0 V) (columnSum d0 V)
      (columnSum r0 V) (columnSum s W0) successors
      h10V hc6t hc7t hc8t hs5 hcases hnine
  refine ⟨hs,terminal,b0,d0,r0,ht,hb,hd,hr0,hcolumns,successors,
    hr5,hr6,hr7,hs6,hs7,?_⟩
  simpa only [hcolumns 9 h9V,hcolumns 10 h10V] using hout

theorem fifteen_e_three_twelve_five_original_next_actual_preserves
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFiveOriginalNextActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelveFiveDownstreamActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s :=
  history.1

#print axioms five_original_tail_actual_preserves_frame
#print axioms refine_fifteen_e_three_twelve_five_original_next_actual
#print axioms fifteen_e_three_twelve_five_original_next_actual_preserves
end Actual196FirstGrowingFifteenEThreeTwelveFiveOriginalNextActual
