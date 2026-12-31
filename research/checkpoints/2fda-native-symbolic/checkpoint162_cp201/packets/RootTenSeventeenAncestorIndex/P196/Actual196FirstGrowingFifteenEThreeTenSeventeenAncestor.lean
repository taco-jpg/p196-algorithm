import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEightIncoming

/-!
On the SAME actual R -> Q -> J -> I history, J8=17 removes the c=1
ancestor alternative. The two extremal Q9 cases retain exact R8/R9
values and all adjacent carry ports. Existing accepted source-balance
and top-source lemmas are referenced, not copied.
-/
namespace Actual196FirstGrowingFifteenEThreeTenSeventeenAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nine_source_next_fields
    (R K A : Nat) (r q : Nat → Nat)
    (hR : 10≤R) (hRK : R+1=K) (ha : Admissible R r)
    (hg : DecimalDigits.carry r R=1)
    (hmap : ∀ i, i<K → nextColumns r R i=q i)
    (hA : 1≤A) (hA8 : A≤8)
    (hr7 : r 7=A+9*DecimalDigits.carry r (R-7))
    (hl8 : DecimalDigits.carry r 8=DecimalDigits.carry r (R-7))
    (hq8 : q 8=9) :
    r 8=9-A+9*DecimalDigits.carry r (R-8) ∧
    DecimalDigits.carry r 9=DecimalDigits.carry r (R-8) ∧
    q 9≤19-A ∧
    (q 9=19-A →
      r 8=9-A ∧ r 9=9 ∧
      DecimalDigits.carry r (R-8)=0 ∧
      DecimalDigits.carry r (R-9)=1 ∧
      DecimalDigits.carry r (R-10)=1 ∧
      DecimalDigits.carry r 9=0 ∧ DecimalDigits.carry r 10=0) := by
  have hb7 := (eThreeNinthFolded% port_bit) r R 7 ha
  have hb8 := (eThreeNinthFolded% port_bit) r R 8 ha
  have hb9 := (eThreeNinthFolded% port_bit) r R 9 ha
  have hb10 := (eThreeNinthFolded% port_bit) r R 10 ha
  have hr8bound := ha.2.2.1 8 (by omega)
  have hr9bound := ha.2.2.1 9 (by omega)
  have hrev7 := (fifteenHeadFrame% reverse_frame) r R 7 ha (by omega)
  have hrev8 := (fifteenHeadFrame% reverse_frame) r R 8 ha (by omega)
  have hrev9 := (fifteenHeadFrame% reverse_frame) r R 9 ha (by omega)
  simp only [Nat.reduceAdd] at hrev7 hrev8 hrev9
  rw [hr7] at hrev7
  have hem8 := (fifteenHeadFrame% growing_emission) r R 8 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub] at hem8
  rw [hmap 8 (by omega),hq8,hl8,hr7] at hem8
  have hAB : A+(9-A)=9 := by omega
  have hbalance : A+(9-A)=
      SevenColumn.lowDigit (r 8) (DecimalDigits.carry r (R-7))+
      SevenColumn.lowDigit (A+9*DecimalDigits.carry r (R-7))
        (DecimalDigits.carry r (R-8)) := by
    rw [hAB]
    exact hem8
  obtain ⟨hshape,hlow⟩ := growing_source_balance A (9-A)
    (DecimalDigits.carry r (R-7)) (r 8)
    (DecimalDigits.carry r (R-8)) (DecimalDigits.carry r (R-9))
    (by omega) (by omega) hb7 (by omega) hb8 hb9
    hrev7 hbalance hrev8
  have hl9 : DecimalDigits.carry r 9=DecimalDigits.carry r (R-8) := by
    change SevenColumn.carry (r 8) (DecimalDigits.carry r 8)=_
    rw [hl8]
    exact hlow
  have hem9 := (fifteenHeadFrame% growing_emission) r R 9 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub] at hem9
  rw [hmap 9 (by omega),hl9,hshape] at hem9
  have hprevious :
      SevenColumn.carry (9-A+9*DecimalDigits.carry r (R-8))
        (DecimalDigits.carry r (R-9))=DecimalDigits.carry r (R-8) := by
    rw [←hshape]
    exact hrev8
  have hupper := (growing_output_bounds (9-A)
    (DecimalDigits.carry r (R-8)) (q 9) (r 9)
    (DecimalDigits.carry r (R-9)) hb8 hb9 hprevious hem9).2
  refine ⟨hshape,hl9,by omega,?_⟩
  intro hmax
  have htopvalue : (9-A)+10=
      SevenColumn.lowDigit (r 9) (DecimalDigits.carry r (R-8))+
      SevenColumn.lowDigit (9-A+9*DecimalDigits.carry r (R-8))
        (DecimalDigits.carry r (R-9)) := by
    have hid : (9-A)+10=19-A := by omega
    rw [hid,←hmax]
    exact hem9
  obtain ⟨hp0,hz1,hx9,hw1,hzero⟩ :=
    (fifteenHeadFrame% growing_top_source_nine) (9-A)
      (DecimalDigits.carry r (R-8)) (r 9)
      (DecimalDigits.carry r (R-9)) (DecimalDigits.carry r (R-10))
      (by omega) (by omega) hb8 (by omega) hb9 hb10 htopvalue hrev9
  have hr8 : r 8=9-A := by simpa only [hp0,Nat.mul_zero,Nat.add_zero] using hshape
  have hl90 : DecimalDigits.carry r 9=0 := hl9.trans hp0
  have hl100 : DecimalDigits.carry r 10=0 := by
    change SevenColumn.carry (r 9) (DecimalDigits.carry r 9)=0
    rw [hl9]
    exact hzero
  exact ⟨hr8,hx9,hp0,hz1,hw1,hl90,hl100⟩

def TenSeventeenAncestorCases
    (c d i9 : Nat) (r : Nat → Nat) (R : Nat) : Prop :=
  c=0 ∧
  (d=0 → i9=14 ∧ r 8=6 ∧ r 9=9 ∧
    DecimalDigits.carry r (R-8)=0 ∧
    DecimalDigits.carry r (R-9)=1 ∧
    DecimalDigits.carry r (R-10)=1 ∧
    DecimalDigits.carry r 9=0 ∧ DecimalDigits.carry r 10=0) ∧
  (i9=16 → d=1 ∧ r 8=8 ∧ r 9=9 ∧
    DecimalDigits.carry r (R-8)=0 ∧
    DecimalDigits.carry r (R-9)=1 ∧
    DecimalDigits.carry r (R-10)=1 ∧
    DecimalDigits.carry r 9=0 ∧ DecimalDigits.carry r 10=0)

theorem ten_seventeen_ancestor_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hR : 10≤R) (hi7 : I 7=10)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hj8 : j 8=17) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    TenSeventeenAncestorCases c d (I 9) r R := by
  have ancestor := history.previous_head.previous_ancestor
  rcases incoming with hsmall | hhigh
  · have he := hsmall.1
    omega
  · obtain ⟨_hj8,hq8,_hqr8,_hqr9,_hjr9,hiCases⟩ := hhigh
    have hcases := history.ancestor_seventh_cases
    rw [hi7] at hcases
    simp only [EThreeHeadNinthCases,Nat.reduceSub] at hcases
    rcases hcases with h00 | h01 | h10
    · obtain ⟨hc0,hd0,hr7,hl8,_hqbound⟩ := h00
      obtain ⟨_shape,_lower,hupper,htop⟩ := nine_source_next_fields
        R K 3 r q hR ancestor.width_step ancestor.source_admissible
        ancestor.growing ancestor.columns (by decide) (by decide) hr7 hl8 hq8
      have hq9 : q 9=16 := by rcases hiCases with hh | hh <;> omega
      have hi9 : I 9=14 := by rcases hiCases with hh | hh <;> omega
      have ht := htop hq9
      refine ⟨history,hc0,?_,?_⟩
      · intro _hd0
        exact ⟨hi9,ht⟩
      · intro hi16
        omega
    · obtain ⟨hc0,hd1,hr7,hl8,_hqbound⟩ := h01
      obtain ⟨_shape,_lower,_hupper,htop⟩ := nine_source_next_fields
        R K 1 r q hR ancestor.width_step ancestor.source_admissible
        ancestor.growing ancestor.columns (by decide) (by decide) hr7 hl8 hq8
      refine ⟨history,hc0,?_,?_⟩
      · intro hd0
        omega
      · intro hi16
        have hq9 : q 9=18 := by rcases hiCases with hh | hh <;> omega
        exact ⟨hd1,htop hq9⟩
    · obtain ⟨_hc1,_hd0,hr7,hl8,_hqbound⟩ := h10
      have hupper := (nine_source_next_fields
        R K 5 r q hR ancestor.width_step ancestor.source_admissible
        ancestor.growing ancestor.columns (by decide) (by decide) hr7 hl8 hq8).2.2.1
      rcases hiCases with hh | hh <;> omega

def FifteenTenSeventeenAncestorActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeActualIncomingHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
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
      TenEightIncomingCases (columnSum i L 9)
        (columnSum q K 8) (columnSum q K 9) (columnSum j S 8) (columnSum j S 9)
        (DecimalDigits.carry (columnSum q K) (K-8))
        (DecimalDigits.carry (columnSum q K) (K-9))
        (DecimalDigits.carry (columnSum j S) (S-9)) ∧
      (columnSum j S 8=17 →
        TenSeventeenAncestorCases bc bd (columnSum i L 9) (columnSum r R) R)

theorem refine_ten_seventeen_ancestor_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) :
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenTenSeventeenAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,guard,ninth,incoming⟩ := history.2
  have next : columnSum j S 8=17 →
      TenSeventeenAncestorCases bc bd (columnSum i L 9) (columnSum r R) R := by
    intro hj8
    exact (ten_seventeen_ancestor_word R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n ninth (by omega) hi7 incoming hj8).2
  exact ⟨saved,saved.1,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,guard,ninth,incoming,next⟩

theorem refine_ten_terminal_eight_ancestor_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenTenSeventeenAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have incoming := (refine_ten_terminal_eight_incoming_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  exact ⟨history,refine_ten_seventeen_ancestor_actual
    t tI L N M V K0 W0 v i h g f e a p c s incoming hi7⟩

#print axioms ten_seventeen_ancestor_word
#print axioms refine_ten_seventeen_ancestor_actual
#print axioms refine_ten_terminal_eight_ancestor_actual

end Actual196FirstGrowingFifteenEThreeTenSeventeenAncestor
