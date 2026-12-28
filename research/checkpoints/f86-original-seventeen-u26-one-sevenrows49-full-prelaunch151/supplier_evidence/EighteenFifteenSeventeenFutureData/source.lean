import P196.Foundations.LychrelDigitSums
namespace P196.Research.EighteenFifteenSeventeenFutureData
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


theorem future_eighteen_fifteen_seventeen_data
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hi : i+2<L) (hqi : q i=18) (hqn : q (i+1)=15) (hq2 : q (i+2)=17)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    nextColumns q L (i+2)=14 ∧
    (nextColumns (nextColumns q L) (L+1) (i+2)=9 ∨
      nextColumns (nextColumns q L) (L+1) (i+2)=10) ∧
    carry (nextColumns q L) (i+3)=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+3)=1 := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry B (i+1)=1 at hBl
  change carry C (i+1)=1 at hCl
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
  have b1 : B (i+1)=15 := by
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
  have c1 : C (i+1)=12 := by
    simpa only [C,Nat.add_assoc,b1,hBl,bh2,Nat.reduceAdd,Nat.reduceMod] using
      row_ng B (L+1) (i+1) hB (by omega) hB0
  have c2 : C (i+2)=9 ∨ C (i+2)=10 := by
    have e := row_ng B (L+1) (i+2) hB (by omega) hB0
    change C (i+2)=(B (i+2)+carry B (i+2))%10+
      (B (i+2)+carry B ((L+1)-((i+2)+1)))%10 at e
    simp only [Nat.add_assoc,Nat.reduceAdd,b2,bl2,Nat.reduceMod] at e
    have bit := row_bit B (L+1) ((L+1)-(i+3)) hB (Nat.sub_le _ _)
    have cases : carry B ((L+1)-(i+3))=0 ∨ carry B ((L+1)-(i+3))=1 := by omega
    rcases cases with a | b
    · simp only [a,Nat.reduceAdd,Nat.reduceMod] at e
      exact Or.inl e
    · simp only [b,Nat.reduceAdd,Nat.reduceMod] at e
      exact Or.inr e
  have cl2 : carry C (i+2)=1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,c1,hCl,Nat.reduceDiv] using row_low C (i+1)
  have bl3 : carry B (i+3)=1 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,b2,bl2,Nat.reduceDiv] using row_low B (i+2)
  have cl3 : carry C (i+3)=1 := by
    rcases c2 with a | b
    · simpa only [Nat.add_assoc,Nat.reduceAdd,a,cl2,Nat.reduceDiv] using row_low C (i+2)
    · simpa only [Nat.add_assoc,Nat.reduceAdd,b,cl2,Nat.reduceDiv] using row_low C (i+2)
  exact ⟨b2,c2,bl3,cl3⟩

#print axioms future_eighteen_fifteen_seventeen_data
end P196.Research.EighteenFifteenSeventeenFutureData
