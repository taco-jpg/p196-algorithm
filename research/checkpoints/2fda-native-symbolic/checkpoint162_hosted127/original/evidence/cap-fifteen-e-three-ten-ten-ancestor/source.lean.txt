import Lean
import P196.Actual196FirstGrowingFifteenEThreeTenEightIncoming
import P196.GrowingZeroReverseNineTailObstruction
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
On the SAME R -> Q -> J -> I history, the surviving J8=8 and Q8!=1
case has Q8=10. The original c/d alternatives retain different R8/R9
restrictions. Two exact boundary subcases use already accepted whole-word
nine-tail results, with their original source, target and adjacent ports.
All other alternatives and the complete original history remain.
-/
namespace Actual196FirstGrowingFifteenEThreeTenTenAncestor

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

private theorem one_ten_source_balance
    (p a z w : Nat)
    (hp : p<2) (_ha : a<19) (hz : z<2) (hw : w<2)
    (hvalue : 10=SevenColumn.lowDigit a p+
      SevenColumn.lowDigit (1+9*p) z)
    (hreverse : SevenColumn.carry a w=z) :
    a=9+9*z ∧ SevenColumn.carry a p=z ∧
      (z=0 → p=0 ∧ w=0) := by
  have ha18 : a≤18 := by omega
  have hpCases : p=0 ∨ p=1 := by omega
  have hzCases : z=0 ∨ z=1 := by omega
  have hcases : (z=0 ∧ p=0 ∧ a=9 ∧ w=0) ∨ (z=1 ∧ a=18) := by
    rcases hpCases with rfl | rfl
    · rcases hzCases with rfl | rfl
      · change 10=a%10+1 at hvalue
        change (a+w)/10=0 at hreverse
        exact Or.inl ⟨rfl,rfl,by omega,by omega⟩
      · change 10=a%10+2 at hvalue
        change (a+w)/10=1 at hreverse
        exact Or.inr ⟨rfl,by omega⟩
    · rcases hzCases with rfl | rfl
      · change 10=(a+1)%10 at hvalue
        omega
      · change 10=(a+1)%10+1 at hvalue
        change (a+w)/10=1 at hreverse
        exact Or.inr ⟨rfl,by omega⟩
  rcases hcases with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · decide +kernel
  · refine ⟨by decide,?_,?_⟩
    · change (18+p)/10=1
      omega
    · intro hbad
      omega

private theorem boundary_eight_source_nine
    (a p z w : Nat)
    (_ha : a<19) (hp : p<2) (hz : z<2) (hw : w<2)
    (hprevious : SevenColumn.carry (9+9*p) z=p)
    (hvalue : 8=SevenColumn.lowDigit a p+
      SevenColumn.lowDigit (9+9*p) z)
    (hreverse : SevenColumn.carry a w=z) :
    p=1 ∧ z=0 ∧ a=9 ∧ w=0 ∧ SevenColumn.carry a p=1 := by
  have hwCases : w=0 ∨ w=1 := by omega
  have hpone : p=1 := by
    by_cases hpzero : p=0
    · have hprevious0 : (9+z)/10=0 := by
        simpa only [hpzero,SevenColumn.carry,Nat.mul_zero,Nat.add_zero]
          using hprevious
      have hzzero : z=0 := by omega
      have hvalue0 : 8=a%10+9 := by
        simpa only [hpzero,hzzero,SevenColumn.lowDigit,Nat.mul_zero,
          Nat.add_zero,Nat.reduceMod] using hvalue
      omega
    · omega
  have hhead : (18+z)%10=8+z := by omega
  have hvalue1 : 8=(a+1)%10+(8+z) := by
    simpa only [hpone,SevenColumn.lowDigit,Nat.mul_one,Nat.reduceAdd,hhead]
      using hvalue
  have hzzero : z=0 := by omega
  have hasmall : a+w<10 := by
    have hreverse0 := hreverse
    rw [hzzero] at hreverse0
    unfold SevenColumn.carry at hreverse0
    omega
  have hanine : a=9 := by
    have hmod : (a+1)%10=0 := by omega
    omega
  have hwzero : w=0 := by
    rcases hwCases with hw0 | hw1
    · exact hw0
    · omega
  have hlow : SevenColumn.carry a p=1 := by
    rw [hanine,hpone]
    all_goals decide +kernel
  exact ⟨hpone,hzzero,hanine,hwzero,hlow⟩

private theorem ten_source_interior_fields
    (R K A B : Nat) (r q : Nat → Nat)
    (hR : 10≤R) (hRK : R+1=K) (ha : Admissible R r)
    (hg : DecimalDigits.carry r R=1)
    (hmap : ∀ i, i<K → nextColumns r R i=q i)
    (hB : 1≤B) (hB8 : B≤8) (hAB : A+B=10)
    (hr7 : r 7=A+9*DecimalDigits.carry r (R-7))
    (hl8 : DecimalDigits.carry r 8=DecimalDigits.carry r (R-7))
    (hq8 : q 8=10) :
    r 8=B+9*DecimalDigits.carry r (R-8) ∧
    DecimalDigits.carry r 9=DecimalDigits.carry r (R-8) ∧
    B≤q 9+1 ∧ q 9≤B+10 := by
  have hb7 := (eThreeNinthFolded% port_bit) r R 7 ha
  have hb8 := (eThreeNinthFolded% port_bit) r R 8 ha
  have hb9 := (eThreeNinthFolded% port_bit) r R 9 ha
  have hr8bound := ha.2.2.1 8 (by omega)
  have hrev7 := (fifteenHeadFrame% reverse_frame) r R 7 ha (by omega)
  have hrev8 := (fifteenHeadFrame% reverse_frame) r R 8 ha (by omega)
  simp only [Nat.reduceAdd] at hrev7 hrev8
  rw [hr7] at hrev7
  have hem8 := (fifteenHeadFrame% growing_emission) r R 8 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub] at hem8
  rw [hmap 8 (by omega),hq8,hl8,hr7] at hem8
  have hbalance : A+B=
      SevenColumn.lowDigit (r 8) (DecimalDigits.carry r (R-7))+
      SevenColumn.lowDigit (A+9*DecimalDigits.carry r (R-7))
        (DecimalDigits.carry r (R-8)) := by
    rw [hAB]
    exact hem8
  obtain ⟨hshape,hlow⟩ := growing_source_balance A B
    (DecimalDigits.carry r (R-7)) (r 8)
    (DecimalDigits.carry r (R-8)) (DecimalDigits.carry r (R-9))
    hB hB8 hb7 (by omega) hb8 hb9 hrev7 hbalance hrev8
  have hl9 : DecimalDigits.carry r 9=DecimalDigits.carry r (R-8) := by
    change SevenColumn.carry (r 8) (DecimalDigits.carry r 8)=_
    rw [hl8]
    exact hlow
  have hem9 := (fifteenHeadFrame% growing_emission) r R 9 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub] at hem9
  rw [hmap 9 (by omega),hl9,hshape] at hem9
  have hprevious :
      SevenColumn.carry (B+9*DecimalDigits.carry r (R-8))
        (DecimalDigits.carry r (R-9))=DecimalDigits.carry r (R-8) := by
    rw [←hshape]
    exact hrev8
  have hbounds := growing_output_bounds B (DecimalDigits.carry r (R-8))
    (q 9) (r 9) (DecimalDigits.carry r (R-9)) hb8 hb9 hprevious hem9
  exact ⟨hshape,hl9,hbounds.1,hbounds.2⟩

private theorem interior_top_next_reverse_zero
    (R K B : Nat) (r q : Nat → Nat)
    (hR : 11≤R) (hRK : R+1=K)
    (ha : Admissible R r) (hq : Admissible K q)
    (hg : DecimalDigits.carry r R=1)
    (hmap : ∀ i, i<K → nextColumns r R i=q i)
    (hB : 1≤B) (hB8 : B≤8)
    (hshape : r 8=B+9*DecimalDigits.carry r (R-8))
    (hl9 : DecimalDigits.carry r 9=DecimalDigits.carry r (R-8))
    (hmax : q 9=B+10) :
    r 8=B ∧ r 9=9 ∧
    DecimalDigits.carry r (R-8)=0 ∧
    DecimalDigits.carry r (R-9)=1 ∧
    DecimalDigits.carry r (R-10)=1 ∧
    DecimalDigits.carry r 9=0 ∧ DecimalDigits.carry r 10=0 ∧
    DecimalDigits.carry q (K-10)=0 := by
  have hb8 := (eThreeNinthFolded% port_bit) r R 8 ha
  have hb9 := (eThreeNinthFolded% port_bit) r R 9 ha
  have hb10 := (eThreeNinthFolded% port_bit) r R 10 ha
  have hr9bound := ha.2.2.1 9 (by omega)
  have hrev9 := (fifteenHeadFrame% reverse_frame) r R 9 ha (by omega)
  simp only [Nat.reduceAdd] at hrev9
  have hem9 := (fifteenHeadFrame% growing_emission) r R 9 ha
    (by omega) (by decide) hg
  simp only [Nat.reduceSub] at hem9
  rw [hmap 9 (by omega),hmax,hl9,hshape] at hem9
  obtain ⟨hp0,hz1,hx9,hw1,hzero⟩ :=
    (fifteenHeadFrame% growing_top_source_nine) B
      (DecimalDigits.carry r (R-8)) (r 9)
      (DecimalDigits.carry r (R-9)) (DecimalDigits.carry r (R-10))
      hB hB8 hb8 (by omega) hb9 hb10 hem9 hrev9
  have hr8 : r 8=B := by
    simpa only [hp0,Nat.mul_zero,Nat.add_zero] using hshape
  have hl90 : DecimalDigits.carry r 9=0 := hl9.trans hp0
  have hl100 : DecimalDigits.carry r 10=0 := by
    change SevenColumn.carry (r 9) (DecimalDigits.carry r 9)=0
    rw [hl9]
    exact hzero
  have hq10 := P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero r q R K 9 ha hq
      hRK.symm (by omega) hg hmap hx9 hl100 hw1
  exact ⟨hr8,hx9,hp0,hz1,hw1,hl90,hl100,hq10⟩

def TenTenAncestorCases
    (c d i9 : Nat) (r q : Nat → Nat) (R K : Nat) : Prop :=
  q 8=10 ∧ DecimalDigits.carry q (K-8)=1 ∧ DecimalDigits.carry q 9=1 ∧
  ((c=0 ∧ d=0 ∧
    r 8=7+9*DecimalDigits.carry r (R-8) ∧
    DecimalDigits.carry r 9=DecimalDigits.carry r (R-8) ∧
    (q 9=7 ∨ q 9=8 ∨ q 9=14 ∨ q 9=16 ∨ q 9=17) ∧
    (q 9=17 →
      r 8=7 ∧ r 9=9 ∧
      DecimalDigits.carry r (R-8)=0 ∧
      DecimalDigits.carry r (R-9)=1 ∧
      DecimalDigits.carry r (R-10)=1 ∧
      DecimalDigits.carry r 9=0 ∧ DecimalDigits.carry r 10=0 ∧
      DecimalDigits.carry q (K-10)=0)) ∨
   (c=0 ∧ d=1 ∧
    r 8=9+9*DecimalDigits.carry r (R-8) ∧
    DecimalDigits.carry r 9=DecimalDigits.carry r (R-8) ∧
    (q 9=8 ∨ q 9=14 ∨ q 9=16 ∨ q 9=17) ∧
    (DecimalDigits.carry r (R-8)=0 →
      r 7=1 ∧ r 8=9 ∧ DecimalDigits.carry r (R-7)=0 ∧
      DecimalDigits.carry r (R-9)=0 ∧
      DecimalDigits.carry q (K-9)=1 ∧ r 9+9=q 9 ∧
      (r 9=5 ∨ r 9=7 ∨ r 9=8)) ∧
    (DecimalDigits.carry q (K-9)=0 →
      q 9=8 ∧ r 8=18 ∧ r 9=9 ∧
      DecimalDigits.carry r (R-8)=1 ∧
      DecimalDigits.carry r (R-9)=0 ∧
      DecimalDigits.carry r (R-10)=0 ∧
      DecimalDigits.carry r 9=1 ∧ DecimalDigits.carry r 10=1 ∧
      DecimalDigits.carry q (K-10)=1)) ∨
   (c=1 ∧ d=0 ∧
    r 8=5+9*DecimalDigits.carry r (R-8) ∧
    DecimalDigits.carry r 9=DecimalDigits.carry r (R-8) ∧
    (q 9=5 ∨ q 9=7 ∨ q 9=8 ∨ q 9=14) ∧
    (DecimalDigits.carry q (K-9)=1 → i9=14 ∧ q 9=14)))

theorem ten_ten_ancestor_word
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hR : 11≤R) (hi7 : I 7=10)
    (incoming : TenEightIncomingCases (I 9) (q 8) (q 9) (j 8) (j 9)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-9)))
    (hj8 : j 8=8) (hq8ne : q 8≠1) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    TenTenAncestorCases c d (I 9) r q R K := by
  have ancestor := history.previous_head.previous_ancestor
  have old := history.previous_ports.previous_incoming
  rcases incoming with hsmall | hhigh
  · obtain ⟨_hj8,hq8cases,hrelation,hiCases⟩ := hsmall
    have hq8 : q 8=10 := hq8cases.resolve_left hq8ne
    have hqb9 := (eThreeNinthFolded% port_bit) q K 9 old.q_admissible
    have hq9cases : q 9=5 ∨ q 9=7 ∨ q 9=8 ∨
        q 9=14 ∨ q 9=16 ∨ q 9=17 := by
      rcases hiCases with h14 | h16 | h17 | h18
      <;> rcases (show DecimalDigits.carry q (K-9)=0 ∨
          DecimalDigits.carry q (K-9)=1 by omega) with h0 | h1
      <;> omega
    have hqrev8 := (eThreeNinthFolded% reverse_frame) q K 8
      old.q_admissible (by have hRK := ancestor.width_step; omega)
    simp only [Nat.reduceAdd] at hqrev8
    rw [hq8] at hqrev8
    have hqr8 : DecimalDigits.carry q (K-8)=1 := by
      unfold SevenColumn.carry at hqrev8
      omega
    have hql9 : DecimalDigits.carry q 9=1 := by
      change (q 8+DecimalDigits.carry q 8)/10=1
      rw [hq8,history.previous_ports.source_lower_eight]
    have hcases := history.ancestor_seventh_cases
    rw [hi7] at hcases
    simp only [EThreeHeadNinthCases,Nat.reduceSub] at hcases
    refine ⟨history,hq8,hqr8,hql9,?_⟩
    rcases hcases with h00 | h01 | h10
    · obtain ⟨hc,hd,hr7,hl8,_hbound⟩ := h00
      obtain ⟨hr8,hl9,hlo,_hhi⟩ := ten_source_interior_fields R K 3 7 r q
        (by omega) ancestor.width_step ancestor.source_admissible ancestor.growing
        ancestor.columns (by decide) (by decide) (by decide) hr7 hl8 hq8
      refine Or.inl ⟨hc,hd,hr8,hl9,by omega,?_⟩
      intro hmax
      exact interior_top_next_reverse_zero R K 7 r q hR ancestor.width_step
        ancestor.source_admissible old.q_admissible ancestor.growing ancestor.columns
        (by decide) (by decide) hr8 hl9 hmax
    · obtain ⟨hc,hd,hr7,hl8,_hbound⟩ := h01
      have ha := ancestor.source_admissible
      have hb7 := (eThreeNinthFolded% port_bit) r R 7 ha
      have hb8 := (eThreeNinthFolded% port_bit) r R 8 ha
      have hb9 := (eThreeNinthFolded% port_bit) r R 9 ha
      have hb10 := (eThreeNinthFolded% port_bit) r R 10 ha
      have hr8bound := ha.2.2.1 8 (by omega)
      have hr9bound := ha.2.2.1 9 (by omega)
      have hrev8 := (fifteenHeadFrame% reverse_frame) r R 8 ha (by omega)
      have hrev9 := (fifteenHeadFrame% reverse_frame) r R 9 ha (by omega)
      simp only [Nat.reduceAdd] at hrev8 hrev9
      have hem8 := (fifteenHeadFrame% growing_emission) r R 8 ha
        (by omega) (by decide) ancestor.growing
      simp only [Nat.reduceSub] at hem8
      rw [ancestor.columns 8 (by have hRK := ancestor.width_step; omega),
        hq8,hl8,hr7] at hem8
      obtain ⟨hr8,hlow,hzero⟩ := one_ten_source_balance
        (DecimalDigits.carry r (R-7)) (r 8)
        (DecimalDigits.carry r (R-8)) (DecimalDigits.carry r (R-9))
        hb7 (by omega) hb8 hb9 hem8 hrev8
      have hl9 : DecimalDigits.carry r 9=DecimalDigits.carry r (R-8) := by
        change SevenColumn.carry (r 8) (DecimalDigits.carry r 8)=_
        rw [hl8]
        exact hlow
      have hem9 := (fifteenHeadFrame% growing_emission) r R 9 ha
        (by omega) (by decide) ancestor.growing
      simp only [Nat.reduceSub] at hem9
      rw [ancestor.columns 9 (by have hRK := ancestor.width_step; omega),hl9,hr8] at hem9
      have hprevious :
          SevenColumn.carry (9+9*DecimalDigits.carry r (R-8))
            (DecimalDigits.carry r (R-9))=DecimalDigits.carry r (R-8) := by
        rw [←hr8]
        exact hrev8
      have hbounds := growing_output_bounds 9 (DecimalDigits.carry r (R-8))
        (q 9) (r 9) (DecimalDigits.carry r (R-9)) hb8 hb9 hprevious hem9
      have hnewcases : q 9=8 ∨ q 9=14 ∨ q 9=16 ∨ q 9=17 := by omega
      refine Or.inr (Or.inl ⟨hc,hd,hr8,hl9,hnewcases,?_,?_⟩)
      · intro hrb8
        obtain ⟨hrb7,hrb9⟩ := hzero hrb8
        have hseven : r 7=1 := by
          simpa only [hrb7,Nat.mul_zero,Nat.add_zero] using hr7
        have height : r 8=9 := by
          simpa only [hrb8,Nat.mul_zero,Nat.add_zero] using hr8
        have hr9small : r 9≤9 := by
          rw [hrb9] at hrev9
          unfold SevenColumn.carry at hrev9
          omega
        have hsum : r 9+9=q 9 := by
          rw [hrb8,hrb9] at hem9
          simp only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero,
            Nat.reduceMod,Nat.mod_eq_of_lt (by omega : r 9<10)] at hem9
          omega
        have hqr9 : DecimalDigits.carry q (K-9)=1 := by
          rcases hiCases with h14 | h16 | h17 | h18 <;> omega
        exact ⟨hseven,height,hrb7,hrb9,hqr9,hsum,by omega⟩
      · intro hqr9
        have hq9 : q 9=8 := by
          rcases hiCases with h14 | h16 | h17 | h18 <;> omega
        have hvalue := hem9
        rw [hq9] at hvalue
        obtain ⟨hrb8,hrb9,hr9,hrb10,hlow10⟩ := boundary_eight_source_nine
          (r 9) (DecimalDigits.carry r (R-8))
          (DecimalDigits.carry r (R-9)) (DecimalDigits.carry r (R-10))
          (by omega) hb8 hb9 hb10 hprevious hvalue hrev9
        have height : r 8=18 := by
          simpa only [hrb8,Nat.mul_one,Nat.reduceAdd] using hr8
        have hl91 : DecimalDigits.carry r 9=1 := hl9.trans hrb8
        have hl101 : DecimalDigits.carry r 10=1 := by
          change SevenColumn.carry (r 9) (DecimalDigits.carry r 9)=1
          rw [hl9]
          exact hlow10
        have hqr10not : DecimalDigits.carry q (K-10)≠0 := by
          intro hqr10
          exact GrowingZeroReverseNineTail.growing_zero_reverse_nine_tail_impossible
            r q R K 10 ha old.q_admissible ancestor.width_step ancestor.columns
            ancestor.growing (by decide) (by omega) hr9 hl101 hrb10 hqr10
        have hqb10 := (eThreeNinthFolded% port_bit) q K 10 old.q_admissible
        have hqr10 : DecimalDigits.carry q (K-10)=1 := by omega
        exact ⟨hq9,height,hr9,hrb8,hrb9,hrb10,hl91,hl101,hqr10⟩
    · obtain ⟨hc,hd,hr7,hl8,_hbound⟩ := h10
      obtain ⟨hr8,hl9,_hlo,hhi⟩ := ten_source_interior_fields R K 5 5 r q
        (by omega) ancestor.width_step ancestor.source_admissible ancestor.growing
        ancestor.columns (by decide) (by decide) (by decide) hr7 hl8 hq8
      refine Or.inr (Or.inr ⟨hc,hd,hr8,hl9,by omega,?_⟩)
      intro hqr9
      rcases hiCases with h14 | h16 | h17 | h18 <;> constructor <;> omega
  · have hj := hhigh.1
    omega

def FifteenTenTenAncestorActualHistory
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
      (columnSum j S 8=8 → columnSum q K 8≠1 →
        TenTenAncestorCases bc bd (columnSum i L 9)
          (columnSum r R) (columnSum q K) R K)

theorem refine_ten_ten_ancestor_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) :
    FifteenTenEightIncomingActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenTenAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,guard,ninth,incoming⟩ := history.2
  have tightened :
      columnSum j S 8=8 → columnSum q K 8≠1 →
      TenTenAncestorCases bc bd (columnSum i L 9)
        (columnSum r R) (columnSum q K) R K := by
    intro hj8 hq8ne
    exact (ten_ten_ancestor_word R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n ninth
      (by omega) hi7 incoming hj8 hq8ne).2
  exact ⟨saved,saved.1,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,
    hgrowj,hgrowq,frame,extension,ports,
    r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,guard,ninth,incoming,tightened⟩

theorem refine_ten_terminal_eight_ten_ancestor_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    FifteenTenTenAncestorActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  have incoming := (refine_ten_terminal_eight_incoming_actual
    t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5).2
  exact ⟨history,(refine_ten_ten_ancestor_actual
    t tI L N M V K0 W0 v i h g f e a p c s incoming hi7).2⟩

#print axioms ten_ten_ancestor_word
#print axioms refine_ten_ten_ancestor_actual
#print axioms refine_ten_terminal_eight_ten_ancestor_actual

end Actual196FirstGrowingFifteenEThreeTenTenAncestor
