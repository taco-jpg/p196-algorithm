import P196.Foundations.LychrelDigitSums
namespace P196.Research.OneEightOneFutureFrames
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

set_option synthInstance.maxSize 4096 in
private theorem finite_pair : ∀ (b : Fin 12) (d e : Fin 2),
    let c := b.val%10+(b.val+d.val)%10
    (b.val+d.val)/10=1 → (c+e.val)/10=1 →
    c%10+(c+e.val)%10≤9 → b.val=9 ∧ c=9 ∧ d.val=1 ∧ e.val=1 := by
  dsimp only
  decide

private theorem small_pair (b c d e : Nat) (hb : b≤11) (hd : d≤1) (he : e≤1)
    (ec : c=b%10+(b+d)%10) (hB : (b+d)/10=1) (hC : (c+e)/10=1)
    (hs : c%10+(c+e)%10≤9) : b=9 ∧ c=9 ∧ d=1 ∧ e=1 := by
  subst c
  exact finite_pair ⟨b,Nat.lt_succ_of_le hb⟩ ⟨d,Nat.lt_succ_of_le hd⟩ ⟨e,Nat.lt_succ_of_le he⟩ hB hC hs

private theorem finite_q_port : ∀ (q : Fin 19) (a : Fin 2),
    q.val%10+1+(q.val+a.val)/10=9 → q.val=8 ∨ q.val=17 := by decide

private theorem q_port (q a : Nat) (hq : q≤18) (ha : a≤1)
    (he : q%10+1+(q+a)/10=9) : q=8 ∨ q=17 :=
  finite_q_port ⟨q,Nat.lt_succ_of_le hq⟩ ⟨a,Nat.lt_succ_of_le ha⟩ he

theorem future_one_eight_one_double_nine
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
    (h8 : q (i+1)=8) (h1 : q (i+2)=1) :
    carry q (i+2)=0 ∧ nextColumns q L (i+2)=9 ∧
    nextColumns (nextColumns q L) (L+1) (i+2)=9 ∧
    carry (nextColumns q L) (i+2)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0 ∧
    carry (nextColumns q L) ((L+1)-(i+3))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+3))=1 := by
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
    exact he.trans (Nat.div_eq_of_lt (bit_one_small _ qb3))
  have ql1 : carry q (i+1)=0 := by rw [row_low q i,hqi,hql]
  have ql2 : carry q (i+2)=0 := by simpa only [Nat.add_assoc,h8,ql1] using row_low q (i+1)
  have bn1 : B (i+1)=9 := by
    simpa only [B,hqi,h8,ql1,qh1] using row_grow q L i hq hi1 hg
  have bn2 : B (i+2)=9 := by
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
  have bb3 := row_bit B (L+1) ((L+1)-(i+3)) hB (Nat.sub_le _ _)
  have bh3 : carry B ((L+1)-(i+3))=1 := nine_high_one _ bb3 (by
    simpa only [Nat.add_assoc,bn2,bh2] using row_high B (L+1) (i+2) hB hi2B)
  have bl2 : carry B (i+2)=0 := by simpa only [Nat.add_assoc,bn1,bl1] using row_low B (i+1)
  have cl2 : carry C (i+2)=0 := by simpa only [Nat.add_assoc,c1,cl1] using row_low C (i+1)
  have cn2 : C (i+2)=9 := by
    simpa only [C,Nat.add_assoc,bn2,bl2,bh3] using row_ng B (L+1) (i+2) hB hi2B hB0
  have cb3 := row_bit C (L+1) ((L+1)-(i+3)) hC (Nat.sub_le _ _)
  have ch3 : carry C ((L+1)-(i+3))=1 := nine_high_one _ cb3 (by
    simpa only [Nat.add_assoc,cn2,ch2] using row_high C (L+1) (i+2) hC hi2B)
  exact ⟨ql2,bn2,cn2,bl2,cl2,bh3,ch3⟩

theorem future_one_double_nine_step
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=1) (hql : carry q i=0)
    (hBi : nextColumns q L i=9)
    (hCi : nextColumns (nextColumns q L) (L+1) i=9)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=1)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1) :
    (q (i+1)=8 ∨ q (i+1)=17) ∧
    carry q (i+1)=0 ∧ nextColumns q L (i+1)=9 ∧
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
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  change B i=9 at hBi
  change C i=9 at hCi
  change carry B i=0 at hBl
  change carry C i=0 at hCl
  change carry B ((L+1)-(i+1))=1 at hBh
  change carry C ((L+1)-(i+1))=1 at hCh
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have hi1B : i+1<L+1 := by omega
  have qb1 := row_bit q L (L-(i+1)) hq (Nat.sub_le _ _)
  have qb2 := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have ql1 : carry q (i+1)=0 := by rw [row_low q i,hqi,hql]
  have bn1 : B (i+1)=q (i+1)%10+1+carry q (L-(i+1)) := by
    have he := row_grow q L i hq hi hg
    simp only [hqi,ql1,Nat.add_zero] at he
    rw [Nat.mod_eq_of_lt (bit_one_small _ qb1)] at he
    simpa only [B,Nat.add_assoc] using he
  have boundB : B (i+1)≤11 := by
    have hm : q (i+1)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have bl1 : carry B (i+1)=0 := by rw [row_low B i,hBi,hBl]
  have cl1 : carry C (i+1)=0 := by rw [row_low C i,hCi,hCl]
  have bb2 := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have cb2 := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
  have bh : (B (i+1)+carry B ((L+1)-(i+2)))/10=1 := by
    simpa only [Nat.add_assoc,hBh] using (row_high B (L+1) (i+1) hB hi1B).symm
  have ch : (C (i+1)+carry C ((L+1)-(i+2)))/10=1 := by
    simpa only [Nat.add_assoc,hCh] using (row_high C (L+1) (i+1) hC hi1B).symm
  have cn1 : C (i+1)=B (i+1)%10+(B (i+1)+carry B ((L+1)-(i+2)))%10 := by
    simpa only [C,Nat.add_assoc,bl1,Nat.add_zero] using row_ng B (L+1) (i+1) hB hi1B hB0
  have small := hsmall (i+1) hi1B
  have ed := row_ng C (L+1) (i+1) hC hi1B hC0
  simp only [Nat.add_assoc,cl1,Nat.add_zero] at ed
  rw [ed] at small
  obtain ⟨b9,c9,bh2,ch2⟩ := small_pair _ _ _ _ boundB bb2 cb2 cn1 bh ch small
  have qh1 : carry q (L-(i+1))=(q (i+1)+carry q (L-(i+2)))/10 := by
    simpa only [Nat.add_assoc] using row_high q L (i+1) hq hi
  have port : q (i+1)%10+1+(q (i+1)+carry q (L-(i+2)))/10=9 := by
    rw [b9,qh1] at bn1
    exact bn1.symm
  exact ⟨q_port _ _ (hq.2.2.1 (i+1) hi) qb2 port,ql1,b9,c9,bl1,cl1,bh2,ch2⟩

#print axioms future_one_eight_one_double_nine
#print axioms future_one_double_nine_step
end P196.Research.OneEightOneFutureFrames
