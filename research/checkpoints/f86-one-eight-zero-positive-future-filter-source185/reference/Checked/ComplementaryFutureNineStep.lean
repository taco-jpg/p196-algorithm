import P196.Foundations.LychrelDigitSums

namespace P196.Research.ComplementaryFutureNineStep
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

private theorem zero_current (b c z : Nat) (hb : b≤1) (hc : c≤1)
    (hz : z=9+(9+b)%10) (hd : (z+1)%10+(z+c)%10≤9) : b=1 ∧ z=9 := by
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases bs with rfl | rfl <;> rcases cs with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hz <;> subst z <;> omega

private theorem finite_zero : ∀ (q : Fin 10) (b c : Fin 2),
    let y := (q.val+1)%10+9
    let z := y%10+(y+b.val)%10
    (y+b.val)/10=1 → (z+1)%10+(z+c.val)%10≤9 → q.val≠3 ∧ q.val≠8 := by decide

private theorem zero_next_filter (q b c y z : Nat)
    (hq : q≤9) (hb : b≤1) (hc : c≤1)
    (hy : y=(q+1)%10+9) (hz : z=y%10+(y+b)%10)
    (hh : (y+b)/10=1) (hd : (z+1)%10+(z+c)%10≤9) : q≠3 ∧ q≠8 := by
  subst y z
  exact finite_zero ⟨q,Nat.lt_succ_of_le hq⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ hh hd

private theorem finite_one : ∀ (q : Fin 19) (b c : Fin 2),
    let y := (q.val+1)%10
    let z := y%10+(y+b.val)%10
    9≤q.val → z%10+(z+c.val)%10≤9 → q.val≠12 ∧ q.val≠17 := by decide

private theorem one_next_filter (q b c y z : Nat)
    (hq : q≤18) (hl : 9≤q) (hb : b≤1) (hc : c≤1)
    (hy : y=(q+1)%10) (hz : z=y%10+(y+b)%10)
    (hd : z%10+(z+c)%10≤9) : q≠12 ∧ q≠17 := by
  subst y z
  exact finite_one ⟨q,Nat.lt_succ_of_le hq⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ hl hd

private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega
private theorem nine_high_same (b n : Nat) (hn : n≤1) (he : b=(9+n)/10) : n=b := by omega
private theorem zero_quotient_upper (q a : Nat) (he : 0=(q+a)/10) : q≤9 := by omega
private theorem one_quotient_lower (q a : Nat) (ha : a≤1) (he : 1=(q+a)/10) : 9≤q := by omega
private theorem two_bits_small (x y : Nat) (hx : x≤1) (hy : y≤1) : x+y<10 := by omega
private theorem small_excludes_large (q : Nat) (hq : q≤9) : q≠12 ∧ q≠17 := by omega
private theorem large_excludes_small (q : Nat) (hq : 9≤q) : q≠3 ∧ q≠8 := by omega

theorem future_nine_step_with_polarity (q : Nat → Nat) (L i b : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hb : b≤1) (hqi : q i=9) (hql : carry q i=1)
    (hqh : carry q (L-i)=b) (hBi : nextColumns q L i=(9+b)%10)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : b=0 → carry (nextColumns (nextColumns q L) (L+1)) i=1) :
    q (i+1)≠3 ∧ q (i+1)≠8 ∧ q (i+1)≠12 ∧ q (i+1)≠17 ∧
    (q (i+1)=9 →
      carry q (i+1)=1 ∧ carry q (L-(i+1))=b ∧
      nextColumns q L (i+1)=(9+b)%10 ∧ carry (nextColumns q L) (i+1)=0 ∧
      carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1-b) := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change ∀ j, j<L+1 → nextColumns C (L+1) j≤9 at hsmall
  change B i=(9+b)%10 at hBi
  change carry B i=0 at hBl
  change b=0 → carry C i=1 at hCl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have hi0 : i<L := Nat.lt_trans (Nat.lt_succ_self i) hi
  have hiC : i+1<L+1 := Nat.lt.step hi
  have hi0C : i<L+1 := Nat.lt.step hi0
  have qnb := row_bit q L (L-(i+1)) hq (Nat.sub_le L (i+1))
  have qhe := row_high q L i hq hi0
  rw [hqh,hqi] at qhe
  have qhn : carry q (L-(i+1))=b := nine_high_same b _ qnb qhe
  have qln : carry q (i+1)=1 := by rw [row_low q i,hqi,hql]
  have bln : carry B (i+1)=0 := by
    rw [row_low B i,hBl,hBi,Nat.add_zero]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
  have eb : B (i+1)=(q (i+1)+1)%10+(9+b)%10 := by
    simpa only [qln,hqi,qhn] using row_grow q L i hq hi hg
  have bb := row_bit B (L+1) ((L+1)-(i+1)) hB (Nat.sub_le _ _)
  have cb := row_bit C (L+1) ((L+1)-(i+1)) hC (Nat.sub_le _ _)
  have ci : C i=((9+b)%10)%10+((9+b)%10+carry B ((L+1)-(i+1)))%10 := by
    simpa only [hBi,hBl,Nat.add_zero] using row_ng B (L+1) i hB hi0C hB0
  have di : (C i+carry C i)%10+(C i+carry C ((L+1)-(i+1)))%10≤9 := by
    rw [← row_ng C (L+1) i hC hi0C hC0]
    exact hsmall i hi0C
  have current : (b=0 → carry B ((L+1)-(i+1))=1) ∧ carry C (i+1)=1-b := by
    have bs : b=0 ∨ b=1 := bit_cases b hb
    rcases bs with rfl | rfl
    · have cli := hCl rfl
      simp only [Nat.reduceAdd,Nat.reduceMod] at ci
      rw [cli] at di
      obtain ⟨bh,cval⟩ := zero_current _ _ _ bb cb ci di
      refine ⟨fun _ => bh,?_⟩
      rw [row_low C i,cval,cli]
    · have cib : C i≤1 := by
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at ci
        calc
          C i = carry B ((L+1)-(i+1))%10 := ci
          _ ≤ carry B ((L+1)-(i+1)) := Nat.mod_le _ _
          _ ≤ 1 := bb
      have clb := row_bit C (L+1) i hC (Nat.le_of_lt hi0C)
      refine ⟨(by intro h; cases h),?_⟩
      rw [row_low C i]
      exact Nat.div_eq_of_lt (two_bits_small _ _ cib clb)
  obtain ⟨bhZero,cln⟩ := current
  have bnb := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have cnb := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
  have ec : C (i+1)=B (i+1)%10+(B (i+1)+carry B ((L+1)-(i+2)))%10 := by
    simpa only [bln,Nat.add_zero,Nat.add_assoc] using row_ng B (L+1) (i+1) hB hiC hB0
  have dn : (C (i+1)+(1-b))%10+(C (i+1)+carry C ((L+1)-(i+2)))%10≤9 := by
    have he := row_ng C (L+1) (i+1) hC hiC hC0
    simp only [cln,Nat.add_assoc] at he
    rw [← he]
    exact hsmall (i+1) hiC
  have qbb := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have qhigh : b=(q (i+1)+carry q (L-(i+2)))/10 := by
    simpa only [qhn,Nat.add_assoc] using row_high q L (i+1) hq hi
  have support : q (i+1)≠3 ∧ q (i+1)≠8 ∧ q (i+1)≠12 ∧ q (i+1)≠17 := by
    have bs : b=0 ∨ b=1 := bit_cases b hb
    rcases bs with rfl | rfl
    · have small : q (i+1)≤9 := zero_quotient_upper _ _ qhigh
      have bh : (B (i+1)+carry B ((L+1)-(i+2)))/10=1 := by
        have he := row_high B (L+1) (i+1) hB hiC
        rw [bhZero rfl] at he
        simpa only [Nat.add_assoc] using he.symm
      have z := zero_next_filter _ _ _ _ _ small bnb cnb
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using eb) ec bh dn
      have other := small_excludes_large _ small
      exact ⟨z.1,z.2,other.1,other.2⟩
    · have lower : 9≤q (i+1) := one_quotient_lower _ _ qbb qhigh
      have z := one_next_filter _ _ _ _ _ (hq.2.2.1 (i+1) hi) lower bnb cnb
        (by simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using eb) ec
        (by simpa only [Nat.sub_self,Nat.add_zero] using dn)
      have other := large_excludes_small _ lower
      exact ⟨other.1,other.2,z.1,z.2⟩
  refine ⟨support.1,support.2.1,support.2.2.1,support.2.2.2,?_⟩
  intro qnine
  refine ⟨qln,qhn,?_,bln,cln⟩
  simpa only [qnine,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using eb

#print axioms future_nine_step_with_polarity
end P196.Research.ComplementaryFutureNineStep
