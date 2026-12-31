import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEightIncoming

/-!
The previously rejected scalar implication becomes valid only after the
SAME genuine R -> Q growing ancestor is supplied. The old scalar
counterexample remains unchanged. All actual witnesses and maps remain.
-/
namespace Actual196FirstGrowingFifteenEThreeTenOneAncestor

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

private theorem one_source_next_upper
    (x y p z r q : Nat)
    (hx : x≤18) (hp : p<2) (hz : z<2) (hr : r<2)
    (hfirst : 1=SevenColumn.lowDigit x p+SevenColumn.lowDigit (1+9*p) z)
    (hreverse : SevenColumn.carry x r=z)
    (hnext : q=SevenColumn.lowDigit y (SevenColumn.carry x p)+
      SevenColumn.lowDigit x r) : q≤10 := by
  have htail : SevenColumn.lowDigit x r≤1 := by
    rcases (show p=0 ∨ p=1 by omega) with rfl | rfl
    <;> rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    <;> rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.lowDigit,SevenColumn.carry,Nat.add_zero,
      Nat.mul_zero,Nat.mul_one,Nat.reduceAdd,Nat.reduceMod] at hfirst hreverse ⊢
    <;> omega
  have hdigit : SevenColumn.lowDigit y (SevenColumn.carry x p)≤9 := by
    unfold SevenColumn.lowDigit
    omega
  omega

def TenOneAncestorCases (c d q9 j9 qr9 : Nat) : Prop :=
  c=0 ∧ d=1 ∧ qr9=0 ∧ q9+1=j9 ∧ (q9=5 ∨ q9=7 ∨ q9=8)

theorem ten_one_ancestor_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hR : 10≤R) (hi7 : I 7=10)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hq8 : q 8=1) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    TenOneAncestorCases c d (q 9) (j 9) (DecimalDigits.carry q (K-9)) := by
  have ancestor := history.previous_head.previous_ancestor
  have hcases := history.ancestor_seventh_cases
  rw [hi7] at hcases
  simp only [EThreeHeadNinthCases,Nat.reduceSub] at hcases
  have hselected : c=0 ∧ d=1 ∧
      r 7=1+9*DecimalDigits.carry r (R-7) ∧
      DecimalDigits.carry r 8=DecimalDigits.carry r (R-7) := by
    rcases hcases with h00 | h01 | h10
    · omega
    · exact ⟨h01.1,h01.2.1,h01.2.2.1,h01.2.2.2.1⟩
    · omega
  obtain ⟨hc0,hd1,hr7,hl8⟩ := hselected
  rcases incoming with hsmall | hhigh
  · obtain ⟨_hj8,_hq8cases,hrelation,hiCases⟩ := hsmall
    have hJrange : 6≤j 9 ∧ j 9≤9 := by
      rcases hiCases with h14 | h16 | h17 | h18 <;> omega
    have hem8 := (fifteenHeadFrame% growing_emission) r R 8
      ancestor.source_admissible (by omega) (by decide) ancestor.growing
    simp only [Nat.reduceSub] at hem8
    rw [ancestor.columns 8 (by have hRK := ancestor.width_step; omega),
      hq8,hl8,hr7] at hem8
    have hreverse8 := (fifteenHeadFrame% reverse_frame) r R 8
      ancestor.source_admissible (by omega)
    simp only [Nat.reduceAdd] at hreverse8
    have hem9 := (fifteenHeadFrame% growing_emission) r R 9
      ancestor.source_admissible (by omega) (by decide) ancestor.growing
    rw [ancestor.columns 9 (by have hRK := ancestor.width_step; omega)] at hem9
    change q 9=SevenColumn.lowDigit (r 9)
      (SevenColumn.carry (r 8) (DecimalDigits.carry r 8))+
      SevenColumn.lowDigit (r 8) (DecimalDigits.carry r (R-9)) at hem9
    rw [hl8] at hem9
    have hupper := one_source_next_upper (r 8) (r 9)
      (DecimalDigits.carry r (R-7)) (DecimalDigits.carry r (R-8))
      (DecimalDigits.carry r (R-9)) (q 9)
      (ancestor.source_admissible.2.2.1 8 (by omega))
      ((eThreeNinthFolded% port_bit) r R 7 ancestor.source_admissible)
      ((eThreeNinthFolded% port_bit) r R 8 ancestor.source_admissible)
      ((eThreeNinthFolded% port_bit) r R 9 ancestor.source_admissible)
      hem8 hreverse8 hem9
    have hqr9 : DecimalDigits.carry q (K-9)=0 := by omega
    have hqj : q 9+1=j 9 := by omega
    have hqcases : q 9=5 ∨ q 9=7 ∨ q 9=8 := by
      rcases hiCases with h14 | h16 | h17 | h18 <;> omega
    exact ⟨history,hc0,hd1,hqr9,hqj,hqcases⟩
  · have hq9 := hhigh.2.1
    omega

def FifteenTenOneAncestorActualHistory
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
      (columnSum q K 8=1 →
        TenOneAncestorCases bc bd (columnSum q K 9) (columnSum j S 9)
          (DecimalDigits.carry (columnSum q K) (K-9)))

theorem refine_ten_one_ancestor_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) :
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenTenOneAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,guard,ninth,incoming⟩ := history.2
  have next : columnSum q K 8=1 →
      TenOneAncestorCases bc bd (columnSum q K 9) (columnSum j S 9)
        (DecimalDigits.carry (columnSum q K) (K-9)) := by
    intro hq8
    exact (ten_one_ancestor_word R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n ninth (by omega) hi7 incoming hq8).2
  exact ⟨saved,saved.1,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,guard,ninth,incoming,next⟩

theorem refine_ten_terminal_eight_one_ancestor_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenTenOneAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have incoming := (refine_ten_terminal_eight_incoming_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  exact ⟨history,refine_ten_one_ancestor_actual
    t tI L N M V K0 W0 v i h g f e a p c s incoming hi7⟩

#print axioms ten_one_ancestor_word
#print axioms refine_ten_one_ancestor_actual
#print axioms refine_ten_terminal_eight_one_ancestor_actual

end Actual196FirstGrowingFifteenEThreeTenOneAncestor
