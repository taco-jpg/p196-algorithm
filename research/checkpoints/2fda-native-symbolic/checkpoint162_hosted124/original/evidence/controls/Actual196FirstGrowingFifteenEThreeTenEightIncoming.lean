import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEightFollowing

/-!
Retain the complete actual ninth-column history while coupling the new
high-terminal I9 alternatives to the SAME two growing predecessors Q/J.
-/
namespace Actual196FirstGrowingFifteenEThreeTenEightIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightFollowing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def TenEightIncomingCases
    (i9 q8 q9 j8 j9 qr8 qr9 jr9 : Nat) : Prop :=
  (j8=8 ∧ (q8=1 ∨ q8=10) ∧ q9+1=j9+9*qr9 ∧
    ((i9=14 ∧ j9=6 ∧ jr9=0) ∨
     (i9=16 ∧ j9=8 ∧ jr9=0) ∨
     (i9=17 ∧ j9=9 ∧ jr9=0) ∨
     (i9=18 ∧ j9=9 ∧ jr9=1))) ∨
  (j8=17 ∧ q8=9 ∧ qr8=1 ∧ qr9=1 ∧ jr9=0 ∧
    ((i9=14 ∧ j9=6 ∧ q9=16) ∨ (i9=16 ∧ j9=8 ∧ q9=18)))

theorem ten_eight_incoming_rejected_conjunct_counterexample :
    ∃ i9 q8 q9 j8 j9 qr8 qr9 qr10 jr9 jr10 : Nat,
    q8≤18 ∧ q9≤18 ∧ j9≤18 ∧
    qr8≤1 ∧ qr9≤1 ∧ qr10≤1 ∧ jr9≤1 ∧ jr10≤1 ∧
    (i9=14 ∨ i9=16 ∨ i9=17 ∨ i9=18) ∧ (j8=8 ∨ j8=17) ∧
    SevenColumn.carry q8 qr9=qr8 ∧ SevenColumn.carry q9 qr10=qr9 ∧
    SevenColumn.carry j9 jr10=jr9 ∧
    j8=SevenColumn.lowDigit q8 0+SevenColumn.lowDigit 7 qr8 ∧
    j9=SevenColumn.lowDigit q9 (SevenColumn.carry q8 0)+SevenColumn.lowDigit q8 qr9 ∧
    i9=SevenColumn.lowDigit j9 (SevenColumn.carry j8 1)+SevenColumn.lowDigit j8 jr9 ∧
    ¬ ((j8=8 ∧ (q8=1 ∨ q8=10) ∧ q9+1=j9+9*qr9 ∧
    ((i9=14 ∧ j9=6 ∧ jr9=0) ∨
     (i9=16 ∧ j9=8 ∧ jr9=0) ∨
     (i9=17 ∧ j9=9 ∧ jr9=0) ∨
     (i9=18 ∧ j9=9 ∧ jr9=1)) ∧
    (q8=1 → qr9=0)) ∨
  (j8=17 ∧ q8=9 ∧ qr8=1 ∧ qr9=1 ∧ jr9=0 ∧
    ((i9=14 ∧ j9=6 ∧ q9=16) ∨ (i9=16 ∧ j9=8 ∧ q9=18)))) := by
  refine ⟨14,1,14,8,6,0,1,0,0,0,?_⟩
  decide +kernel

theorem ten_eight_incoming_scalar
    (i9 q8 q9 j8 j9 qr8 qr9 qr10 jr9 jr10 : Nat)
    (hq8 : q8≤18) (hq9 : q9≤18) (hj9 : j9≤18)
    (hqr8 : qr8≤1) (hqr9 : qr9≤1) (hqr10 : qr10≤1)
    (hjr9 : jr9≤1) (hjr10 : jr10≤1)
    (hi9 : i9=14 ∨ i9=16 ∨ i9=17 ∨ i9=18)
    (hj8 : j8=8 ∨ j8=17)
    (hQ8 : SevenColumn.carry q8 qr9=qr8)
    (hQ9 : SevenColumn.carry q9 qr10=qr9)
    (hJ9 : SevenColumn.carry j9 jr10=jr9)
    (hQJ8 : j8=SevenColumn.lowDigit q8 0+SevenColumn.lowDigit 7 qr8)
    (hQJ9 : j9=SevenColumn.lowDigit q9 (SevenColumn.carry q8 0)+
      SevenColumn.lowDigit q8 qr9)
    (hJI9 : i9=SevenColumn.lowDigit j9 (SevenColumn.carry j8 1)+
      SevenColumn.lowDigit j8 jr9) :
    TenEightIncomingCases i9 q8 q9 j8 j9 qr8 qr9 jr9 := by
  have hq8cases : q8=1 ∨ q8=9 ∨ q8=10 := by
    rcases hj8 with rfl | rfl
    <;> rcases (show qr8=0 ∨ qr8=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hQ8 hQJ8
    <;> omega
  have hJupper : j9≤11 := by
    have hzero : SevenColumn.lowDigit q9 0≤9 := by
      unfold SevenColumn.lowDigit
      omega
    have hone : SevenColumn.lowDigit q9 1≤9 := by
      unfold SevenColumn.lowDigit
      omega
    rcases hq8cases with rfl | rfl | rfl
    <;> rcases hj8 with rfl | rfl
    <;> rcases (show qr8=0 ∨ qr8=1 by omega) with rfl | rfl
    <;> rcases (show qr9=0 ∨ qr9=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hQ8 hQJ8 hQJ9 hzero hone
    <;> omega
  have hj9cases : j9=6 ∨ j9=8 ∨ j9=9 := by
    clear hQJ9
    rcases hj8 with rfl | rfl
    <;> rcases hi9 with rfl | rfl | rfl | rfl
    <;> rcases (show jr9=0 ∨ jr9=1 by omega) with rfl | rfl
    <;> simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hJ9 hJI9
    <;> omega
  rcases hj9cases with rfl | rfl | rfl
  <;> rcases hq8cases with rfl | rfl | rfl
  <;> rcases hj8 with rfl | rfl
  <;> rcases (show qr8=0 ∨ qr8=1 by omega) with rfl | rfl
  <;> rcases (show qr9=0 ∨ qr9=1 by omega) with rfl | rfl
  <;> rcases (show jr9=0 ∨ jr9=1 by omega) with rfl | rfl
  <;> simp only [TenEightIncomingCases,SevenColumn.carry,SevenColumn.lowDigit,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    at hQ8 hQ9 hJ9 hQJ8 hQJ9 hJI9 ⊢
  <;> omega

theorem ten_eight_incoming_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hi7 : I 7=10) (hi8 : I 8=11)
    (hi9 : I 9=14 ∨ I 9=16 ∨ I 9=17 ∨ I 9=18) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)) := by
  have hp := history.previous_ports
  have incoming := hp.previous_incoming
  have h9K : 9<K := by
    have hR := history.ancestor_width
    have hRK := history.previous_head.previous_ancestor.width_step
    omega
  have h9S : 9<S := by have hKS := incoming.width_qj; omega
  have hj8 : j 8=8 ∨ j 8=17 := by
    have hc := history.ten_ninth hi7
    rw [hi8] at hc
    omega
  have hQ8 := (eThreeFolded% reverse_frame) q K 8 incoming.q_admissible (by omega)
  have hQ9 := (eThreeFolded% reverse_frame) q K 9 incoming.q_admissible h9K
  have hJ9 := (eThreeFolded% reverse_frame) j S 9 incoming.j_admissible h9S
  simp only [Nat.reduceAdd] at hQ8 hQ9 hJ9
  have hQJ8 := (eThreeFolded% growing_emission)
    q K 8 incoming.q_admissible (by omega) (by decide) incoming.grow_q
  rw [incoming.map_qj 8 (by omega),hp.source_lower_eight] at hQJ8
  simp only [Nat.reduceSub] at hQJ8
  rw [hp.source_seven,hi7] at hQJ8
  simp only [Nat.reduceSub] at hQJ8
  have hQJ9 := (eThreeFolded% growing_emission)
    q K 9 incoming.q_admissible h9K (by decide) incoming.grow_q
  rw [incoming.map_qj 9 h9S] at hQJ9
  change j 9=SevenColumn.lowDigit (q 9)
    (SevenColumn.carry (q 8) (DecimalDigits.carry q 8))+
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q (K-9)) at hQJ9
  rw [hp.source_lower_eight] at hQJ9
  have hJI9 := (eThreeFolded% growing_emission)
    j S 9 incoming.j_admissible h9S (by decide) incoming.grow_j
  rw [incoming.map_ji 9 (by have hSL := incoming.width_ji; omega)] at hJI9
  change I 9=SevenColumn.lowDigit (j 9)
    (SevenColumn.carry (j 8) (DecimalDigits.carry j 8))+
    SevenColumn.lowDigit (j 8) (DecimalDigits.carry j (S-9)) at hJI9
  rw [hp.middle_lower_eight] at hJI9
  exact ⟨history,ten_eight_incoming_scalar
    (I 9) (q 8) (q 9) (j 8) (j 9)
    (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
    (DecimalDigits.carry q (K-10)) (DecimalDigits.carry j (S-9))
    (DecimalDigits.carry j (S-10))
    (incoming.q_admissible.2.2.1 8 (by omega))
    (incoming.q_admissible.2.2.1 9 h9K)
    (incoming.j_admissible.2.2.1 9 h9S)
    (DecimalDigits.carry_bounded q K incoming.q_admissible.2.2.1 _ (Nat.sub_le K 8))
    (DecimalDigits.carry_bounded q K incoming.q_admissible.2.2.1 _ (Nat.sub_le K 9))
    (DecimalDigits.carry_bounded q K incoming.q_admissible.2.2.1 _ (Nat.sub_le K 10))
    (DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 _ (Nat.sub_le S 9))
    (DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 _ (Nat.sub_le S 10))
    hi9 hj8 hQ8 hQ9 hJ9 hQJ8 hQJ9 hJI9⟩

def FifteenTenEightIncomingActualHistory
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
        (DecimalDigits.carry (columnSum j S) (S-9))

theorem refine_ten_terminal_eight_incoming_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have saved := history
  have high := (actual_ten_terminal_eight_following_cases
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  have hi9 : columnSum i L 9=14 ∨ columnSum i L 9=16 ∨
      columnSum i L 9=17 ∨ columnSum i L 9=18 := by
    rcases high with h14 | h16 | h17 | h18
    · exact Or.inl h14.1
    · exact Or.inr (Or.inl h16.1)
    · exact Or.inr (Or.inr (Or.inl h17.1))
    · exact Or.inr (Or.inr (Or.inr h18.1))
  have hi8 := (Actual196C2BOneHighSeventhTerminalEight.actual_ten_terminal_eight_next
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2.1
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,guard,ninth⟩ := history.2
  have incoming := (ten_eight_incoming_word R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n ninth hi7 hi8 hi9).2
  exact ⟨saved,saved.1,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,guard,ninth,incoming⟩

#print axioms ten_eight_incoming_rejected_conjunct_counterexample
#print axioms ten_eight_incoming_scalar
#print axioms ten_eight_incoming_word
#print axioms refine_ten_terminal_eight_incoming_actual

end Actual196FirstGrowingFifteenEThreeTenEightIncoming
