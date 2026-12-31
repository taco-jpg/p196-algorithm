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

private theorem incoming_head_cases
    (q8 j8 qr8 qr9 : Nat)
    (hq8 : q8≤18) (hqr8 : qr8≤1) (hqr9 : qr9≤1)
    (hj8 : j8=8 ∨ j8=17)
    (hQ8 : SevenColumn.carry q8 qr9=qr8)
    (hQJ8 : j8=SevenColumn.lowDigit q8 0+SevenColumn.lowDigit 7 qr8) :
    (q8=1 ∧ j8=8 ∧ qr8=0) ∨
    (q8=10 ∧ j8=8 ∧ qr8=1) ∨
    (q8=9 ∧ j8=17 ∧ qr8=1 ∧ qr9=1) := by
  rcases hj8 with rfl | rfl
  <;> rcases (show qr8=0 ∨ qr8=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hQ8 hQJ8
  <;> omega

private theorem incoming_middle_upper
    (q8 q9 j8 j9 qr8 qr9 : Nat)
    (hqr9 : qr9≤1)
    (heads : (q8=1 ∧ j8=8 ∧ qr8=0) ∨
      (q8=10 ∧ j8=8 ∧ qr8=1) ∨
      (q8=9 ∧ j8=17 ∧ qr8=1 ∧ qr9=1))
    (hQJ9 : j9=SevenColumn.lowDigit q9 (SevenColumn.carry q8 0)+
      SevenColumn.lowDigit q8 qr9) : j9≤11 := by
  rcases heads with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_,rfl⟩
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hQJ9
    omega

private theorem incoming_middle_cases
    (i9 j8 j9 jr9 jr10 : Nat)
    (bounds : j9≤18 ∧ j9≤11)
    (hjr9 : jr9≤1) (hjr10 : jr10≤1)
    (hi9 : i9=14 ∨ i9=16 ∨ i9=17 ∨ i9=18)
    (hj8 : j8=8 ∨ j8=17)
    (hJ9 : SevenColumn.carry j9 jr10=jr9)
    (hJI9 : i9=SevenColumn.lowDigit j9 (SevenColumn.carry j8 1)+
      SevenColumn.lowDigit j8 jr9) :
    (j8=8 ∧
      ((i9=14 ∧ j9=6 ∧ jr9=0) ∨
       (i9=16 ∧ j9=8 ∧ jr9=0) ∨
       (i9=17 ∧ j9=9 ∧ jr9=0) ∨
       (i9=18 ∧ j9=9 ∧ jr9=1))) ∨
    (j8=17 ∧ jr9=0 ∧
      ((i9=14 ∧ j9=6) ∨ (i9=16 ∧ j9=8))) := by
  have hupper := bounds.2
  rcases hj8 with rfl | rfl
  <;> rcases hi9 with rfl | rfl | rfl | rfl
  <;> rcases (show jr9=0 ∨ jr9=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hJ9 hJI9
  <;> omega

private theorem incoming_eight_balance
    (q8 q9 j9 qr9 qr10 : Nat)
    (hq8 : q8=1 ∨ q8=10) (_hq9 : q9≤18)
    (hjlow : 6≤j9) (hjupper : j9≤9)
    (hqr9 : qr9≤1) (hqr10 : qr10≤1)
    (hQ9 : SevenColumn.carry q9 qr10=qr9)
    (hQJ9 : j9=SevenColumn.lowDigit q9 (SevenColumn.carry q8 0)+
      SevenColumn.lowDigit q8 qr9) :
    q9+1=j9+9*qr9 := by
  rcases hq8 with rfl | rfl
  <;> rcases (show qr9=0 ∨ qr9=1 by omega) with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hQ9 hQJ9
  <;> omega

private theorem incoming_seventeen_balance
    (q9 j9 qr10 : Nat) (_hq9 : q9≤18) (hqr10 : qr10≤1)
    (hj9 : j9=6 ∨ j9=8)
    (hQ9 : SevenColumn.carry q9 qr10=1)
    (hQJ9 : j9=SevenColumn.lowDigit q9 0+SevenColumn.lowDigit 9 1) :
    q9=j9+10 := by
  rcases hj9 with rfl | rfl
  <;> simp only [SevenColumn.carry,SevenColumn.lowDigit,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hQ9 hQJ9
  <;> omega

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
  have heads := incoming_head_cases q8 j8 qr8 qr9
    hq8 hqr8 hqr9 hj8 hQ8 hQJ8
  have hupper := incoming_middle_upper q8 q9 j8 j9 qr8 qr9
    hqr9 heads hQJ9
  have middle := incoming_middle_cases i9 j8 j9 jr9 jr10
    ⟨hj9,hupper⟩ hjr9 hjr10 hi9 hj8 hJ9 hJI9
  rcases middle with ⟨hj8eight,casesEight⟩ | ⟨hj8seventeen,hjrzero,casesSeventeen⟩
  · have hq8eight : q8=1 ∨ q8=10 := by
      rcases heads with h1 | h10 | h9
      · exact Or.inl h1.1
      · exact Or.inr h10.1
      · have hwrong := h9.2.1
        cases (hj8eight.symm.trans hwrong)
    have hjrange : 6≤j9 ∧ j9≤9 := by
      rcases casesEight with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
      all_goals decide +kernel
    have balance := incoming_eight_balance q8 q9 j9 qr9 qr10
      hq8eight hq9 hjrange.1 hjrange.2 hqr9 hqr10 hQ9 hQJ9
    exact Or.inl ⟨hj8eight,hq8eight,balance,casesEight⟩
  · have hhead : q8=9 ∧ qr8=1 ∧ qr9=1 := by
      rcases heads with h1 | h10 | h9
      · have hwrong := h1.2.1
        cases (hj8seventeen.symm.trans hwrong)
      · have hwrong := h10.2.1
        cases (hj8seventeen.symm.trans hwrong)
      · exact ⟨h9.1,h9.2.2.1,h9.2.2.2⟩
    rcases hhead with ⟨hqe,hqr8e,hqr9e⟩
    have hqcarry := hQ9
    rw [hqr9e] at hqcarry
    have hqemit := hQJ9
    rw [hqe,hqr9e] at hqemit
    change j9=SevenColumn.lowDigit q9 0+SevenColumn.lowDigit 9 1 at hqemit
    have hjcases : j9=6 ∨ j9=8 := by
      rcases casesSeventeen with h14 | h16
      · exact Or.inl h14.2
      · exact Or.inr h16.2
    have balance := incoming_seventeen_balance q9 j9 qr10
      hq9 hqr10 hjcases hqcarry hqemit
    have tailCases :
        (i9=14 ∧ j9=6 ∧ q9=16) ∨ (i9=16 ∧ j9=8 ∧ q9=18) := by
      rcases casesSeventeen with h14 | h16
      · exact Or.inl ⟨h14.1,h14.2,
          by simpa only [h14.2,Nat.reduceAdd] using balance⟩
      · exact Or.inr ⟨h16.1,h16.2,
          by simpa only [h16.2,Nat.reduceAdd] using balance⟩
    exact Or.inr ⟨hj8seventeen,hqe,hqr8e,hqr9e,hjrzero,tailCases⟩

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
