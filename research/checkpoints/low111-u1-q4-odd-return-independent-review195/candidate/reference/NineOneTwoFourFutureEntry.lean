import NineZeroLowFutureTransition

namespace P196.Research.NineOneTwoFourFutureEntry
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem same_nine_one_two_four_future_entry
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=9) (hql : carry q i=1)
    (hBl : carry (nextColumns q L) (i+1)=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0)
    (hnext : q (i+1)=1 ∨ q (i+1)=2 ∨ q (i+1)=4) :
    carry q (i+1)=1 ∧ carry q (L-(i+1))=0 ∧
    nextColumns q L (i+1)=q (i+1)+10 ∧
    nextColumns (nextColumns q L) (L+1) (i+1)=
      2*q (i+1)+carry (nextColumns q L) ((L+1)-(i+2)) ∧
    ((q (i+1)=1 ∧ nextColumns (nextColumns q L) (L+1) (i+1)=
        2+carry (nextColumns q L) ((L+1)-(i+2))) ∨
     (q (i+1)=2 ∧ carry (nextColumns q L) ((L+1)-(i+2))=0 ∧
        nextColumns (nextColumns q L) (L+1) (i+1)=4) ∨
     (q (i+1)=4 ∧ carry (nextColumns q L) ((L+1)-(i+2))=1 ∧
        carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=1 ∧
        nextColumns (nextColumns q L) (L+1) (i+1)=9)) ∧
    carry q (i+2)=0 ∧ carry (nextColumns q L) (i+2)=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0 := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  change carry B (i+1)=0 at hBl
  change carry C (i+1)=0 at hCl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L+1) hB
  have valueBound : q (i+1)≤4 := by omega
  have qLow : carry q (i+1)=1 := by
    have step : carry q (i+1)=(q i+carry q i)/10 := rfl
    simpa only [hqi,hql,Nat.reduceAdd,Nat.reduceDiv] using step
  have dBit := carry_bounded q L hq.2.2.1 (L-(i+2)) (Nat.sub_le _ _)
  have backIndex : L-1-(i+1)=L-(i+2) := by omega
  have qBack : carry q (L-(i+1))=0 := by
    have step := (folded_carry_transition q L (i+1) hi hq.2.2.2.1).2
    rw [backIndex] at step
    omega
  have iInside : i<L := by omega
  have growIndex : L-1-i=L-(i+1) := by omega
  have reflectedDigit : extended q L (L-(i+1))=9 := by
    have step := folded_delay_update q L i iInside hq.2.2.2.1
    simpa only [growIndex,hqi,qBack,Nat.add_zero,Nat.reduceMod] using step
  have bValue : B (i+1)=q (i+1)+10 := by
    have step := folded_emission_overflow q L (i+1) hi hg
    change B (i+1)=(q (i+1)+carry q (i+1))%10+
      extended q L (L-(i+1)) at step
    rw [qLow,reflectedDigit] at step
    omega
  let b := carry B ((L+1)-(i+2))
  let c := carry C ((L+1)-(i+2))
  have bBit : b≤1 := carry_bounded B (L+1) hB.2.2.1 _ (Nat.sub_le _ _)
  have cBit : c≤1 := carry_bounded C (L+1) hC.2.2.1 _ (Nat.sub_le _ _)
  have nextBackIndex : (L+1)-1-(i+1)=(L+1)-(i+2) := by omega
  have cValue : C (i+1)=2*q (i+1)+b := by
    have step := folded_emission_no_overflow B (L+1) (i+1) (by omega)
      hB.2.2.2.1 hB0
    change C (i+1)=(B (i+1)+carry B (i+1))%10+
      (B (i+1)+carry B ((L+1)-1-(i+1)))%10 at step
    rw [nextBackIndex,hBl,bValue] at step
    change C (i+1)=(q (i+1)+10+0)%10+(q (i+1)+10+b)%10 at step
    omega
  have small : C (i+1)%10+(C (i+1)+c)%10≤9 := by
    have step := folded_emission_no_overflow C (L+1) (i+1) (by omega)
      hC.2.2.2.1 hC0
    rw [nextBackIndex,hCl,Nat.add_zero] at step
    change nextColumns C (L+1) (i+1)=C (i+1)%10+(C (i+1)+c)%10 at step
    rw [←step]
    exact hsmall (i+1) (by omega)
  have correlated :
      (q (i+1)=1 ∧ C (i+1)=2+b) ∨
      (q (i+1)=2 ∧ b=0 ∧ C (i+1)=4) ∨
      (q (i+1)=4 ∧ b=1 ∧ c=1 ∧ C (i+1)=9) := by
    rcases hnext with one | two | four
    · exact Or.inl ⟨one,by omega⟩
    · exact Or.inr (Or.inl ⟨two,by omega,by omega⟩)
    · exact Or.inr (Or.inr ⟨four,by omega,by omega,by omega⟩)
  have nextQLow : carry q (i+2)=0 := by
    have step : carry q ((i+1)+1)=(q (i+1)+carry q (i+1))/10 := rfl
    simp only [Nat.add_assoc,Nat.reduceAdd,qLow] at step
    omega
  have nextBLow : carry B (i+2)=1 := by
    have step : carry B ((i+1)+1)=(B (i+1)+carry B (i+1))/10 := rfl
    simp only [Nat.add_assoc,Nat.reduceAdd,bValue,hBl,Nat.add_zero] at step
    omega
  have nextCLow : carry C (i+2)=0 := by
    have step : carry C ((i+1)+1)=(C (i+1)+carry C (i+1))/10 := rfl
    simp only [Nat.add_assoc,Nat.reduceAdd,cValue,hCl,Nat.add_zero] at step
    omega
  exact ⟨qLow,qBack,bValue,cValue,correlated,nextQLow,nextBLow,nextCLow⟩

#print axioms same_nine_one_two_four_future_entry
end P196.Research.NineOneTwoFourFutureEntry
