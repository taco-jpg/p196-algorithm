import P196.Foundations.LychrelDigitSums
namespace P196.Research.OneZeroLowFutureExclusions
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

private def bn (v a : Nat) := v%10+(1+(v+a)/10)%10
private def cn (v a b : Nat) := (bn v a)%10+(bn v a+b)%10
private def good (v a b c : Nat) := (cn v a b)%10+(cn v a b+c)%10≤9

private theorem finite_bad : ∀ (a b c : Fin 2),
    ¬good 2 a.val b.val c.val ∧ ¬good 7 a.val b.val c.val ∧
    ¬good 11 a.val b.val c.val ∧ ¬good 16 a.val b.val c.val := by
  unfold good cn bn
  decide

private theorem scalar (v a b c : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hg : good v a b c) : v≠2 ∧ v≠7 ∧ v≠11 ∧ v≠16 := by
  have f := finite_bad ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro h;subst v;exact f.1 hg
  · intro h;subst v;exact f.2.1 hg
  · intro h;subst v;exact f.2.2.1 hg
  · intro h;subst v;exact f.2.2.2 hg

private theorem bit_one_small (b : Nat) (hb : b≤1) : 1+b<10 := by omega
private theorem bit_two_small (b : Nat) (hb : b≤1) : 2+b<10 := by omega

theorem future_one_zero_low_exclusions (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=1) (hql : carry q i=0)
    (hBi : nextColumns q L i=1) (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0) :
    q (i+1)≠2 ∧ q (i+1)≠7 ∧ q (i+1)≠11 ∧ q (i+1)≠16 := by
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
  have hiB : i<L+1 := Nat.lt.step hi0
  have hi1B : i+1<L+1 := Nat.lt.step hi
  have a := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have b := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have c := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
  have qh1 : carry q (L-(i+1))=(q (i+1)+carry q (L-(i+2)))/10 := by
    simpa only [Nat.add_assoc] using row_high q L (i+1) hq hi
  have ql1 : carry q (i+1)=0 := by rw [row_low q i,hqi,hql]
  have bn1 : B (i+1)=bn (q (i+1)) (carry q (L-(i+2))) := by
    have he := row_grow q L i hq hi hg
    simpa only [B,bn,hqi,ql1,qh1,Nat.add_zero] using he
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
  have cn1 : C (i+1)=cn (q (i+1)) (carry q (L-(i+2)))
      (carry B ((L+1)-(i+2))) := by
    have he := row_ng B (L+1) (i+1) hB hi1B hB0
    simpa only [C,cn,Nat.add_assoc,bn1,bl1,Nat.add_zero] using he
  have small := hsmall (i+1) hi1B
  have ed := row_ng C (L+1) (i+1) hC hi1B hC0
  simp only [Nat.add_assoc,cn1,cl1,Nat.add_zero] at ed
  rw [ed] at small
  exact scalar _ _ _ _ a b c small

#print axioms future_one_zero_low_exclusions
end P196.Research.OneZeroLowFutureExclusions
