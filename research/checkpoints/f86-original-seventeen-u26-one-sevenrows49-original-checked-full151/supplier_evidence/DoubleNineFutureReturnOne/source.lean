import OneDoubleNineFutureStep
namespace P196.Research.DoubleNineFutureReturnOne
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneDoubleNineFutureStep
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

private theorem nine_carry_one (b : Nat) (hb : b≤1) (e : 1=(9+b)/10) : b=1 := by omega
private theorem one_small (b : Nat) (hb : b≤1) : 1+b<10 := by omega

theorem future_double_nine_return_one
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hi : i+1<L) (hqi : q i=8 ∨ q i=17) (hql : carry q i=0)
    (hNext : q (i+1)=1)
    (hBi : nextColumns q L i=9)
    (hCi : nextColumns (nextColumns q L) (L+1) i=9)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=1)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1) :
    ((q i=8 ∧ carry q (i+1)=0) ∨ (q i=17 ∧ carry q (i+1)=1)) ∧
    nextColumns q L (i+1)=9 ∧
    nextColumns (nextColumns q L) (L+1) (i+1)=9 ∧
    carry (nextColumns q L) (i+1)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0 ∧
    carry (nextColumns q L) ((L+1)-(i+2))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=1 := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change B i=9 at hBi
  change C i=9 at hCi
  change carry B i=0 at hBl
  change carry C i=0 at hCl
  change carry B ((L+1)-(i+1))=1 at hBh
  change carry C ((L+1)-(i+1))=1 at hCh
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have qb := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have qh : carry q (L-(i+1))=0 := by
    have e := row_high q L (i+1) hq hi
    simp only [Nat.add_assoc,hNext] at e
    exact e.trans (Nat.div_eq_of_lt (one_small _ qb))
  have qcases : (q i=8 ∧ carry q (i+1)=0) ∨ (q i=17 ∧ carry q (i+1)=1) := by
    rcases hqi with h8 | h17
    · exact Or.inl ⟨h8,by rw [row_low q i,h8,hql]⟩
    · exact Or.inr ⟨h17,by rw [row_low q i,h17,hql]⟩
  have b1 : B (i+1)=9 := by
    have e := row_grow q L i hq hi hg
    rcases qcases with ⟨h8,l0⟩ | ⟨h17,l1⟩
    · simpa only [B,hNext,h8,l0,qh] using e
    · simpa only [B,hNext,h17,l1,qh] using e
  have bl1 : carry B (i+1)=0 := by rw [row_low B i,hBi,hBl]
  have cl1 : carry C (i+1)=0 := by rw [row_low C i,hCi,hCl]
  have bh2 : carry B ((L+1)-(i+2))=1 := by
    have e := row_high B (L+1) (i+1) hB (by omega)
    simp only [Nat.add_assoc,hBh,b1] at e
    exact nine_carry_one _ (row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)) e
  have c1 : C (i+1)=9 := by
    have e := row_ng B (L+1) (i+1) hB (by omega) hB0
    simpa only [C,Nat.add_assoc,b1,bl1,bh2] using e
  have ch2 : carry C ((L+1)-(i+2))=1 := by
    have e := row_high C (L+1) (i+1) hC (by omega)
    simp only [Nat.add_assoc,hCh,c1] at e
    exact nine_carry_one _ (row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)) e
  exact ⟨qcases,b1,c1,bl1,cl1,bh2,ch2⟩

theorem future_one_double_nine_two_step
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+2<L) (hqi : q i=1) (hTwo : q (i+2)=1)
    (hBi : nextColumns q L i=9)
    (hCi : nextColumns (nextColumns q L) (L+1) i=9)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=1)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1) :
    (q (i+1)=8 ∨ q (i+1)=17) ∧ carry q (i+1)=0 ∧
    ((q (i+1)=8 ∧ carry q (i+2)=0) ∨ (q (i+1)=17 ∧ carry q (i+2)=1)) ∧
    nextColumns q L (i+2)=9 ∧
    nextColumns (nextColumns q L) (L+1) (i+2)=9 ∧
    carry (nextColumns q L) (i+2)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0 ∧
    carry (nextColumns q L) ((L+1)-(i+3))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+3))=1 := by
  obtain ⟨qc,ql1,b1,c1,bl1,cl1,bh2,ch2⟩ :=
    future_one_double_nine_step_unrestricted_low q L i hq hB hg hB0 hC0 hsmall
      (by omega) hqi hBi hCi hBl hCl hBh hCh
  have ret := future_double_nine_return_one q L (i+1) hq hB hg hB0 hC0
    (by omega) qc ql1 (by simpa only [Nat.add_assoc] using hTwo) b1 c1 bl1 cl1
    (by simpa only [Nat.add_assoc] using bh2) (by simpa only [Nat.add_assoc] using ch2)
  refine ⟨qc,ql1,?_⟩
  simpa only [Nat.add_assoc] using ret

#print axioms future_double_nine_return_one
#print axioms future_one_double_nine_two_step
end P196.Research.DoubleNineFutureReturnOne
