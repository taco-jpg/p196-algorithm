import P196.Foundations.LychrelDigitSums

namespace P196.Research.ComplementaryFutureNineSixteenBound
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

private theorem nine_high_one (a : Nat) (ha : a≤1) (h : 1=(9+a)/10) : a=1 := by omega
private theorem two_bits_small (a b : Nat) (ha : a≤1) (hb : b≤1) : a+b<10 := by omega
private theorem seven_small_forces_zero (b c z : Nat) (hb : b≤1) (hc : c≤1)
    (hz : z=7+(7+b)%10) (hd : z%10+(z+c)%10≤9) : b=0 := by
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases bs with h0 | h1
  · exact h0
  · rcases cs with c0 | c1 <;> rw [h1] at hz <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at hz <;> subst z <;> omega

private theorem finite_bound : ∀ (q : Fin 19) (a : Fin 2),
    (q.val+1)%10+(16+(q.val+a.val)/10)%10≤9 → q.val≤11 := by decide

private theorem scalar_bound (q a b y : Nat) (hq : q≤18) (ha : a≤1)
    (hb : b=(q+a)/10) (hy : y=(q+1)%10+(16+b)%10) (hl : y≤9) : q≤11 := by
  subst b y
  exact finite_bound ⟨q,Nat.lt_succ_of_le hq⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hl

theorem future_nine_sixteen_next_bound (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+2<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=9) (hqn : q (i+1)=16) (hql : carry q i=1)
    (hBi : nextColumns q L i=0) (hBl : carry (nextColumns q L) i=0) :
    q (i+2)≤11 := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  change B i=0 at hBi
  change carry B i=0 at hBl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have hi0 : i<L := by omega
  have hi1 : i+1<L := by omega
  have hiB : i<L+1 := Nat.lt.step hi0
  have hi1B : i+1<L+1 := Nat.lt.step hi1
  have hi2B : i+2<L+1 := Nat.lt.step hi
  have qtail := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have qhigh := row_high q L (i+1) hq hi1
  rw [hqn] at qhigh
  have qhn : carry q (L-(i+1))=1 := by
    change carry q (L-(i+1))=(16+carry q (L-(i+2)))/10 at qhigh
    omega
  have qln : carry q (i+1)=1 := by rw [row_low q i,hqi,hql]
  have qlnn : carry q (i+2)=1 := by
    simpa only [Nat.add_assoc,hqn,qln] using row_low q (i+1)
  have bn : B (i+1)=7 := by
    simpa only [hqn,qln,hqi,qhn,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi1 hg
  have bln : carry B (i+1)=0 := by rw [row_low B i,hBi,hBl]
  have bb := row_bit B (L+1) ((L+1)-(i+1)) hB (Nat.sub_le _ _)
  have ci : C i=carry B ((L+1)-(i+1))%10 := by
    simpa only [hBi,hBl,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using row_ng B (L+1) i hB hiB hB0
  have cib : C i≤1 := calc
    C i = carry B ((L+1)-(i+1))%10 := ci
    _ ≤ carry B ((L+1)-(i+1)) := Nat.mod_le _ _
    _ ≤ 1 := bb
  have clb := row_bit C (L+1) i hC (Nat.le_of_lt hiB)
  have cln : carry C (i+1)=0 := by
    rw [row_low C i]
    exact Nat.div_eq_of_lt (two_bits_small _ _ cib clb)
  have bnb := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have cnb := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
  have cn : C (i+1)=7+(7+carry B ((L+1)-(i+2)))%10 := by
    simpa only [Nat.add_assoc,bn,bln,Nat.reduceAdd,Nat.reduceMod] using row_ng B (L+1) (i+1) hB hi1B hB0
  have dn : C (i+1)%10+(C (i+1)+carry C ((L+1)-(i+2)))%10≤9 := by
    have he := row_ng C (L+1) (i+1) hC hi1B hC0
    simp only [Nat.add_assoc,cln,Nat.add_zero] at he
    rw [←he]
    exact hsmall (i+1) hi1B
  have bh : carry B ((L+1)-(i+2))=0 := seven_small_forces_zero _ _ _ bnb cnb cn dn
  have bnnHigh := row_high B (L+1) (i+2) hB hi2B
  rw [bh] at bnnHigh
  have bnnBound : B (i+2)≤9 := by omega
  have qnnBit := row_bit q L (L-(i+3)) hq (Nat.sub_le _ _)
  have qnnHigh : carry q (L-(i+2))=(q (i+2)+carry q (L-(i+3)))/10 := by
    simpa only [Nat.add_assoc] using row_high q L (i+2) hq hi
  have bnn : B (i+2)=(q (i+2)+1)%10+(16+carry q (L-(i+2)))%10 := by
    simpa only [Nat.add_assoc,hqn,qlnn] using row_grow q L (i+1) hq hi hg
  exact scalar_bound _ _ _ _ (hq.2.2.1 (i+2) hi) qnnBit qnnHigh bnn bnnBound

#print axioms future_nine_sixteen_next_bound
end P196.Research.ComplementaryFutureNineSixteenBound
