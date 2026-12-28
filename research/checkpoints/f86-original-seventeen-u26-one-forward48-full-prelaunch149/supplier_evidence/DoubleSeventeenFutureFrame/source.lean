import P196.Foundations.LychrelDigitSums
namespace P196.Research.DoubleSeventeenFutureFrame
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h


theorem future_double_seventeen_excludes_sixteen
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+2<L) (hqi : q i=17) (hqn : q (i+1)=17)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    q (i+2)≠16 := by
  intro hq2
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change carry B (i+1)=1 at hBl
  change carry C (i+1)=1 at hCl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have ql1 : carry q (i+1)=1 := by
    have bit := row_bit q L i hq (by omega)
    rw [row_low q i,hqi]
    omega
  have ql2 : carry q (i+2)=1 := by
    simpa only [Nat.add_assoc,hqn,ql1,Nat.reduceAdd,Nat.reduceDiv] using row_low q (i+1)
  have qh1 : carry q (L-(i+1))=1 := by
    have e := row_high q L (i+1) hq (by omega)
    have bit := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
    simp only [Nat.add_assoc,Nat.reduceAdd,hqn] at e
    omega
  have qh2 : carry q (L-(i+2))=1 := by
    have e := row_high q L (i+2) hq hi
    have bit := row_bit q L (L-(i+3)) hq (Nat.sub_le _ _)
    simp only [Nat.add_assoc,Nat.reduceAdd,hq2] at e
    omega
  have b1 : B (i+1)=16 := by
    simpa only [B,hqi,hqn,ql1,qh1,Nat.reduceAdd,Nat.reduceMod] using
      row_grow q L i hq (by omega) hg
  have b2 : B (i+2)=15 := by
    simpa only [B,Nat.add_assoc,hqn,hq2,ql2,qh2,Nat.reduceAdd,Nat.reduceMod] using
      row_grow q L (i+1) hq (by omega) hg
  have bl2 : carry B (i+2)=1 := by
    simpa only [Nat.add_assoc,b1,hBl,Nat.reduceAdd,Nat.reduceDiv] using row_low B (i+1)
  have bh2 : carry B ((L+1)-(i+2))=1 := by
    have e := row_high B (L+1) (i+2) hB (by omega)
    have bit := row_bit B (L+1) ((L+1)-(i+3)) hB (Nat.sub_le _ _)
    simp only [Nat.add_assoc,Nat.reduceAdd,b2] at e
    omega
  have c1 : C (i+1)=14 := by
    simpa only [C,Nat.add_assoc,b1,hBl,bh2,Nat.reduceAdd,Nat.reduceMod] using
      row_ng B (L+1) (i+1) hB (by omega) hB0
  have c2 : 11≤C (i+2) ∧ C (i+2)≤12 := by
    have e := row_ng B (L+1) (i+2) hB (by omega) hB0
    change C (i+2)=(B (i+2)+carry B (i+2))%10+
      (B (i+2)+carry B ((L+1)-((i+2)+1)))%10 at e
    simp only [Nat.add_assoc,Nat.reduceAdd,b2,bl2,Nat.reduceMod] at e
    have bit := row_bit B (L+1) ((L+1)-(i+3)) hB (Nat.sub_le _ _)
    have cases : carry B ((L+1)-(i+3))=0 ∨ carry B ((L+1)-(i+3))=1 := by omega
    rcases cases with a | b
    · simp only [a,Nat.reduceAdd,Nat.reduceMod] at e
      omega
    · simp only [b,Nat.reduceAdd,Nat.reduceMod] at e
      omega
  have ch2 : carry C ((L+1)-(i+2))=1 := by
    have e := row_high C (L+1) (i+2) hC (by omega)
    have bit := row_bit C (L+1) ((L+1)-(i+3)) hC (Nat.sub_le _ _)
    simp only [Nat.add_assoc,Nat.reduceAdd] at e
    omega
  have small : nextColumns C (L+1) (i+1)≤9 := hsmall (i+1) (by omega)
  rw [row_ng C (L+1) (i+1) hC (by omega) hC0] at small
  simp only [Nat.add_assoc,c1,hCl,ch2,Nat.reduceAdd,Nat.reduceMod] at small
  omega


theorem future_double_seventeen_fifteen_frame
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+2<L) (hqi : q i=17) (hqn : q (i+1)=17) (hq2 : q (i+2)=15)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    nextColumns q L (i+2)=14 ∧
    nextColumns (nextColumns q L) (L+1) (i+2)=9 ∧
    carry (nextColumns q L) (i+3)=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+3)=1 ∧
    carry (nextColumns q L) ((L+1)-(i+3))=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+3))=0 := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change carry B (i+1)=1 at hBl
  change carry C (i+1)=1 at hCl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have ql1 : carry q (i+1)=1 := by
    have bit := row_bit q L i hq (by omega)
    rw [row_low q i,hqi]
    omega
  have ql2 : carry q (i+2)=1 := by
    simpa only [Nat.add_assoc,hqn,ql1,Nat.reduceAdd,Nat.reduceDiv] using row_low q (i+1)
  have qh1 : carry q (L-(i+1))=1 := by
    have e := row_high q L (i+1) hq (by omega)
    have bit := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
    simp only [Nat.add_assoc,Nat.reduceAdd,hqn] at e
    omega
  have qh2 : carry q (L-(i+2))=1 := by
    have e := row_high q L (i+2) hq hi
    have bit := row_bit q L (L-(i+3)) hq (Nat.sub_le _ _)
    simp only [Nat.add_assoc,Nat.reduceAdd,hq2] at e
    omega
  have b1 : B (i+1)=16 := by
    simpa only [B,hqi,hqn,ql1,qh1,Nat.reduceAdd,Nat.reduceMod] using
      row_grow q L i hq (by omega) hg
  have b2 : B (i+2)=14 := by
    simpa only [B,Nat.add_assoc,hqn,hq2,ql2,qh2,Nat.reduceAdd,Nat.reduceMod] using
      row_grow q L (i+1) hq (by omega) hg
  have bl2 : carry B (i+2)=1 := by
    simpa only [Nat.add_assoc,b1,hBl,Nat.reduceAdd,Nat.reduceDiv] using row_low B (i+1)
  have bh2 : carry B ((L+1)-(i+2))=1 := by
    have e := row_high B (L+1) (i+2) hB (by omega)
    have bit := row_bit B (L+1) ((L+1)-(i+3)) hB (Nat.sub_le _ _)
    simp only [Nat.add_assoc,Nat.reduceAdd,b2] at e
    omega
  have c1 : C (i+1)=14 := by
    simpa only [C,Nat.add_assoc,b1,hBl,bh2,Nat.reduceAdd,Nat.reduceMod] using
      row_ng B (L+1) (i+1) hB (by omega) hB0
  have cl2 : carry C (i+2)=1 := by
    simpa only [Nat.add_assoc,c1,hCl,Nat.reduceAdd,Nat.reduceDiv] using row_low C (i+1)
  have ch2 : carry C ((L+1)-(i+2))=0 := by
    have small : nextColumns C (L+1) (i+1)≤9 := hsmall (i+1) (by omega)
    rw [row_ng C (L+1) (i+1) hC (by omega) hC0] at small
    simp only [Nat.add_assoc,c1,hCl,Nat.reduceAdd,Nat.reduceMod] at small
    have bit := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
    have cases : carry C ((L+1)-(i+2))=0 ∨ carry C ((L+1)-(i+2))=1 := by omega
    rcases cases with h0 | h1
    · exact h0
    · simp only [h1,Nat.reduceAdd,Nat.reduceMod] at small
      omega
  have ec2 := row_ng B (L+1) (i+2) hB (by omega) hB0
  change C (i+2)=(B (i+2)+carry B (i+2))%10+
    (B (i+2)+carry B ((L+1)-((i+2)+1)))%10 at ec2
  simp only [Nat.add_assoc,Nat.reduceAdd,b2,bl2,Nat.reduceMod] at ec2
  have bcBit := row_bit B (L+1) ((L+1)-(i+3)) hB (Nat.sub_le _ _)
  have ccBit := row_bit C (L+1) ((L+1)-(i+3)) hC (Nat.sub_le _ _)
  have eh := row_high C (L+1) (i+2) hC (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd,ch2] at eh
  have bc0 : carry B ((L+1)-(i+3))=0 := by
    have cases : carry B ((L+1)-(i+3))=0 ∨ carry B ((L+1)-(i+3))=1 := by omega
    rcases cases with b0 | b1
    · exact b0
    · simp only [b1,Nat.reduceAdd,Nat.reduceMod] at ec2
      omega
  have c2 : C (i+2)=9 := by
    simpa only [bc0,Nat.reduceAdd,Nat.reduceMod] using ec2
  have cc0 : carry C ((L+1)-(i+3))=0 := by
    rw [c2] at eh
    omega
  have bl3 : carry B (i+3)=1 := by
    simpa only [Nat.add_assoc,b2,bl2,Nat.reduceAdd,Nat.reduceDiv] using row_low B (i+2)
  have cl3 : carry C (i+3)=1 := by
    simpa only [Nat.add_assoc,c2,cl2,Nat.reduceAdd,Nat.reduceDiv] using row_low C (i+2)
  exact ⟨b2,c2,bl3,cl3,bc0,cc0⟩


#print axioms future_double_seventeen_excludes_sixteen
#print axioms future_double_seventeen_fifteen_frame
end P196.Research.DoubleSeventeenFutureFrame
