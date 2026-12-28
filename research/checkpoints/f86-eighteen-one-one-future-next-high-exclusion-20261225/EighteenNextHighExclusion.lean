import P196.Foundations.LychrelDigitSums
namespace P196.Research.EighteenNextHighExclusion
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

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


private theorem large_emission_impossible (y z b c : Nat)
    (hy : y=17 ∨ y=18) (hb : b≤1) (hc : c≤1)
    (hz : z=(y+1)%10+(y+b)%10) (hs : (z+1)%10+(z+c)%10≤9) : False := by
  have bc : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases hy with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hz <;> subst z <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hs <;> omega

theorem future_eighteen_one_one_next_high_exclusion
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=18)
    (hBl : carry (nextColumns q L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    q (i+1)≠17 ∧ q (i+1)≠18 := by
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
  have impossible (large : q (i+1)=17 ∨ q (i+1)=18) : False := by
    have bounds : 17≤q (i+1) ∧ q (i+1)≤18 := by omega
    have qh1 : carry q (L-(i+1))=1 := by
      have eq := row_high q L (i+1) hq hi
      simp only [Nat.add_assoc,Nat.reduceAdd] at eq
      have bit := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
      omega
    have be : B (i+1)=q (i+1) := by
      have eq := row_grow q L i hq hi hg
      rw [hqi,ql1,qh1] at eq
      rcases large with a | b
      · simpa only [B,a,Nat.reduceAdd,Nat.reduceMod] using eq
      · simpa only [B,b,Nat.reduceAdd,Nat.reduceMod] using eq
    have ce : C (i+1)=(q (i+1)+1)%10+(q (i+1)+carry B ((L+1)-(i+2)))%10 := by
      simpa only [C,Nat.add_assoc,hBl,be] using row_ng B (L+1) (i+1) hB (by omega) hB0
    have small : (C (i+1)+1)%10+(C (i+1)+carry C ((L+1)-(i+2)))%10≤9 := by
      have hs : nextColumns C (L+1) (i+1)≤9 := hsmall (i+1) (by omega)
      rw [row_ng C (L+1) (i+1) hC (by omega) hC0] at hs
      simpa only [Nat.add_assoc,hCl] using hs
    exact large_emission_impossible (q (i+1)) (C (i+1))
      (carry B ((L+1)-(i+2))) (carry C ((L+1)-(i+2))) large
      (row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _))
      (row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)) ce small
  exact ⟨fun h => impossible (Or.inl h),fun h => impossible (Or.inr h)⟩

#print axioms future_eighteen_one_one_next_high_exclusion
end P196.Research.EighteenNextHighExclusion
