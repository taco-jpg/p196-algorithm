import P196.Foundations.LychrelDigitSums
namespace P196.Research.OneEightExcludesTwo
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

private theorem bit_one_small (b : Nat) (hb : b≤1) : 1+b<10 := by omega
private theorem bit_two_small (b : Nat) (hb : b≤1) : 2+b<10 := by omega
private theorem bit_eight_small (b : Nat) (hb : b≤1) : 8+b<10 := by omega
private theorem nine_high_one (b : Nat) (hb : b≤1) (he : 1=(9+b)/10) : b=1 := by omega

private theorem finite_prefix : ∀ (b c : Fin 2),
    let x := 9+(9+b.val)%10
    x%10+(x+c.val)%10≤9 → b.val=1 ∧ c.val=1 ∧ x=9 := by decide

private theorem prefix_small (b c x : Nat) (hb : b≤1) (hc : c≤1)
    (he : x=9+(9+b)%10) (hs : x%10+(x+c)%10≤9) : b=1 ∧ c=1 ∧ x=9 := by
  subst x
  exact finite_prefix ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ hs

theorem future_one_eight_excludes_two
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+2<L) (hqi : q i=1) (hql : carry q i=0)
    (hBi : nextColumns q L i=1) (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (h8 : q (i+1)=8) :
    q (i+2)≠2 := by
  intro h1
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  change B i=1 at hBi
  change carry B i=0 at hBl
  change carry C i=0 at hCl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have hi0 : i<L := by omega
  have hi1 : i+1<L := by omega
  have hiB : i<L+1 := by omega
  have hi1B : i+1<L+1 := by omega
  have hi2B : i+2<L+1 := by omega
  have qb2 := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have qb3 := row_bit q L (L-(i+3)) hq (Nat.sub_le _ _)
  have qh1 : carry q (L-(i+1))=0 := by
    have he := row_high q L (i+1) hq hi1
    simp only [Nat.add_assoc,h8] at he
    exact he.trans (Nat.div_eq_of_lt (bit_eight_small _ qb2))
  have qh2 : carry q (L-(i+2))=0 := by
    have he := row_high q L (i+2) hq hi
    simp only [Nat.add_assoc,h1] at he
    exact he.trans (Nat.div_eq_of_lt (bit_two_small _ qb3))
  have ql1 : carry q (i+1)=0 := by rw [row_low q i,hqi,hql]
  have ql2 : carry q (i+2)=0 := by simpa only [Nat.add_assoc,h8,ql1] using row_low q (i+1)
  have bn1 : B (i+1)=9 := by
    simpa only [B,hqi,h8,ql1,qh1] using row_grow q L i hq hi1 hg
  have bn2 : B (i+2)=10 := by
    have he := row_grow q L (i+1) hq (by simpa only [Nat.add_assoc] using hi) hg
    simpa only [B,Nat.add_assoc,h8,h1,ql2,qh2] using he
  have bl1 : carry B (i+1)=0 := by rw [row_low B i,hBi,hBl]
  have bcur := row_bit B (L+1) ((L+1)-(i+1)) hB (Nat.sub_le _ _)
  have ci : C i=2+carry B ((L+1)-(i+1)) := by
    have he := row_ng B (L+1) i hB hiB hB0
    rw [hBi,hBl] at he
    rw [Nat.mod_eq_of_lt (bit_one_small _ bcur)] at he
    simpa only [C,←Nat.add_assoc,Nat.reduceAdd,Nat.reduceMod] using he
  have cl1 : carry C (i+1)=0 := by
    rw [row_low C i,ci,hCl,Nat.add_zero]
    exact Nat.div_eq_of_lt (bit_two_small _ bcur)
  have bb2 := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have cb2 := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
  have cn1 : C (i+1)=9+(9+carry B ((L+1)-(i+2)))%10 := by
    simpa only [C,Nat.add_assoc,bn1,bl1,Nat.add_zero,Nat.reduceMod] using row_ng B (L+1) (i+1) hB hi1B hB0
  have small := hsmall (i+1) hi1B
  have ed := row_ng C (L+1) (i+1) hC hi1B hC0
  simp only [Nat.add_assoc,cl1,Nat.add_zero] at ed
  rw [ed] at small
  obtain ⟨bh2,ch2,c1⟩ := prefix_small _ _ _ bb2 cb2 cn1 small
  have bl2 : carry B (i+2)=0 := by simpa only [Nat.add_assoc,bn1,bl1] using row_low B (i+1)
  have cl2 : carry C (i+2)=0 := by simpa only [Nat.add_assoc,c1,cl1] using row_low C (i+1)
  have bb3 := row_bit B (L+1) ((L+1)-(i+3)) hB (Nat.sub_le _ _)
  have cb3 := row_bit C (L+1) ((L+1)-(i+3)) hC (Nat.sub_le _ _)
  have cn2 : C (i+2)=carry B ((L+1)-(i+3)) := by
    have he := row_ng B (L+1) (i+2) hB hi2B hB0
    simp only [Nat.add_assoc,bn2,bl2,Nat.add_zero,Nat.reduceMod,Nat.zero_add] at he
    have rem : (10+carry B ((L+1)-(i+3)))%10=carry B ((L+1)-(i+3)) := by omega
    simpa only [C,rem] using he
  have high := row_high C (L+1) (i+2) hC hi2B
  simp only [Nat.add_assoc,Nat.reduceAdd] at high
  rw [ch2,cn2] at high
  omega

#print axioms future_one_eight_excludes_two
end P196.Research.OneEightExcludesTwo
