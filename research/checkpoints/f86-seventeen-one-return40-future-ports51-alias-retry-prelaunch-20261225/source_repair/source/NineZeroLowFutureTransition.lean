import P196.Foundations.LychrelDigitSums

namespace P196.Research.NineZeroLowFutureTransition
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


private theorem zero_low_bad_digit (y z b c : Nat)
    (hb : b≤1) (hc : c≤1)
    (ez : z=y%10+(y+b)%10) (hd : z%10+(z+c)%10≤9) :
    y≠3 ∧ y≠8 ∧ y≠13 ∧ y≠18 := by
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  have bad : y=3 ∨ y=8 ∨ y=13 ∨ y=18 → False := by
    intro hy
    rcases hy with rfl | rfl | rfl | rfl <;>
      rcases bs with rfl | rfl <;> rcases cs with rfl | rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at ez <;> subst z <;> omega
  exact ⟨fun h => bad (Or.inl h),
    fun h => bad (Or.inr (Or.inl h)),
    fun h => bad (Or.inr (Or.inr (Or.inl h))),
    fun h => bad (Or.inr (Or.inr (Or.inr h)))⟩

private theorem nine_zero_next_filter (x k d y z b c : Nat)
    (hd : d≤1) (hb : b≤1) (hc : c≤1)
    (ek : k=(x+d)/10) (ey : y=(x+1)%10+(9+k)%10)
    (ez : z=y%10+(y+b)%10) (small : z%10+(z+c)%10≤9) :
    x≠3 ∧ x≠8 ∧ x≠12 ∧ x≠17 := by
  have bad := zero_low_bad_digit y z b c hb hc ez small
  refine ⟨?_,?_,?_,?_⟩
  · intro x3
    have k0 : k=0 := by omega
    have y13 : y=13 := by
      simpa only [x3,k0,Nat.reduceAdd,Nat.reduceMod] using ey
    exact bad.2.2.1 y13
  · intro x8
    have k0 : k=0 := by omega
    have y18 : y=18 := by
      simpa only [x8,k0,Nat.reduceAdd,Nat.reduceMod] using ey
    exact bad.2.2.2 y18
  · intro x12
    have k1 : k=1 := by omega
    have y3 : y=3 := by
      simpa only [x12,k1,Nat.reduceAdd,Nat.reduceMod] using ey
    exact bad.1 y3
  · intro x17
    have k1 : k=1 := by omega
    have y8 : y=8 := by
      simpa only [x17,k1,Nat.reduceAdd,Nat.reduceMod] using ey
    exact bad.2.1 y8

private theorem nine_zero_small_ports (b c z : Nat)
    (hb : b≤1) (hc : c≤1)
    (ez : z=9+(9+b)%10) (small : z%10+(z+c)%10≤9) :
    b=1 ∧ z=9 ∧ c=1 := by
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases bs with rfl | rfl <;> rcases cs with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at ez <;> subst z <;> omega

theorem future_ten_nine_zero_low_entry
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hqi : q i=10) (hqnext : q (i+1)=9)
    (hBl : carry (nextColumns q L) (i+1)=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=1) :
    carry q (i+1)=1 ∧
    nextColumns q L (i+1)=carry q (L-(i+1)) ∧
    nextColumns (nextColumns q L) (L+1) (i+1)≤3 ∧
    carry (nextColumns q L) (i+2)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0 := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry B (i+1)=0 at hBl
  change carry C (i+1)=1 at hCl
  have qiBit := row_bit q L i hq (by omega)
  have kBit := row_bit q L (L-(i+1)) hq (Nat.sub_le _ _)
  have bBit := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have ql : carry q (i+1)=1 := by
    have he := row_low q i
    rw [hqi] at he
    omega
  have tenMod : (10+carry q (L-(i+1)))%10=carry q (L-(i+1)) := by omega
  have bval : B (i+1)=carry q (L-(i+1)) := by
    have he := row_grow q L i hq hi hg
    simpa only [hqi,hqnext,ql,tenMod,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
      using he
  have kSmall : carry q (L-(i+1))<10 := by omega
  have kbSmall : carry q (L-(i+1))+carry B ((L+1)-(i+2))<10 := by omega
  have cval : C (i+1)=2*carry q (L-(i+1))+carry B ((L+1)-(i+2)) := by
    have he := row_ng B (L+1) (i+1) hB (by omega) hB0
    change C (i+1)=(B (i+1)+carry B (i+1))%10+
      (B (i+1)+carry B ((L+1)-((i+1)+1)))%10 at he
    simp only [Nat.add_assoc,Nat.reduceAdd,bval,hBl,Nat.add_zero,
      Nat.mod_eq_of_lt kSmall,Nat.mod_eq_of_lt kbSmall] at he
    omega
  have cSmall : C (i+1)+1<10 := by omega
  have bl : carry B (i+2)=0 := by
    have he := row_low B (i+1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,bval,hBl,Nat.add_zero,
      Nat.div_eq_of_lt kSmall] using he
  have cl : carry C (i+2)=0 := by
    have he := row_low C (i+1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,hCl,Nat.div_eq_of_lt cSmall] using he
  have cBound : C (i+1)≤3 := by omega
  exact ⟨ql,bval,cBound,bl,cl⟩

theorem future_nine_zero_next_low_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hqi : q i=9) (hql : carry q i=1)
    (hBl : carry (nextColumns q L) (i+1)=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0) :
    carry q (i+1)=1 ∧
    q (i+1)≠3 ∧ q (i+1)≠8 ∧ q (i+1)≠12 ∧ q (i+1)≠17 ∧
    (q (i+1)=9 →
      carry q (i+2)=1 ∧
      carry q (L-(i+2))=carry q (L-(i+1)) ∧
      carry (nextColumns q L) (i+2)=0 ∧
      carry (nextColumns (nextColumns q L) (L+1)) (i+2)=0 ∧
      ((carry q (L-(i+1))=0 ∧
        nextColumns q L (i+1)=9 ∧
        nextColumns (nextColumns q L) (L+1) (i+1)=9 ∧
        carry (nextColumns q L) ((L+1)-(i+2))=1 ∧
        carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+2))=1) ∨
       (carry q (L-(i+1))=1 ∧
        nextColumns q L (i+1)=0 ∧
        nextColumns (nextColumns q L) (L+1) (i+1)=
          carry (nextColumns q L) ((L+1)-(i+2))))) := by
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
  have ql : carry q (i+1)=1 := by rw [row_low q i,hqi,hql]
  have kBit := row_bit q L (L-(i+1)) hq (Nat.sub_le _ _)
  have dBit := row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)
  have bBit := row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _)
  have cBit := row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)
  have ek : carry q (L-(i+1))=
      (q (i+1)+carry q (L-(i+2)))/10 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using row_high q L (i+1) hq hi
  have eb : B (i+1)=(q (i+1)+1)%10+(9+carry q (L-(i+1)))%10 := by
    simpa only [hqi,ql] using row_grow q L i hq hi hg
  have ec : C (i+1)=B (i+1)%10+(B (i+1)+carry B ((L+1)-(i+2)))%10 := by
    simpa only [C,Nat.add_assoc,Nat.reduceAdd,hBl,Nat.add_zero] using
      row_ng B (L+1) (i+1) hB (by omega) hB0
  have small : C (i+1)%10+(C (i+1)+carry C ((L+1)-(i+2)))%10≤9 := by
    have he := row_ng C (L+1) (i+1) hC (by omega) hC0
    simp only [Nat.add_assoc,Nat.reduceAdd,hCl,Nat.add_zero] at he
    rw [←he]
    exact hsmall (i+1) (by omega)
  have support := nine_zero_next_filter (q (i+1)) (carry q (L-(i+1)))
    (carry q (L-(i+2))) (B (i+1)) (C (i+1))
    (carry B ((L+1)-(i+2))) (carry C ((L+1)-(i+2)))
    dBit bBit cBit ek eb ec small
  refine ⟨ql,support.1,support.2.1,support.2.2.1,support.2.2.2,?_⟩
  intro nextNine
  have qlAfter : carry q (i+2)=1 := by
    have he := row_low q (i+1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,nextNine,ql] using he
  have backSame : carry q (L-(i+2))=carry q (L-(i+1)) := by
    rw [nextNine] at ek
    omega
  have bval : B (i+1)=(9+carry q (L-(i+1)))%10 := by
    simpa only [nextNine,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using eb
  have bSmall : B (i+1)<10 := by
    rw [bval]
    exact Nat.mod_lt _ (by decide)
  have blAfter : carry B (i+2)=0 := by
    have he := row_low B (i+1)
    simpa only [Nat.add_assoc,Nat.reduceAdd,hBl,Nat.add_zero,
      Nat.div_eq_of_lt bSmall] using he
  have kcases : carry q (L-(i+1))=0 ∨ carry q (L-(i+1))=1 := by omega
  rcases kcases with k0 | k1
  · have b9 : B (i+1)=9 := by
      simpa only [k0,Nat.add_zero,Nat.reduceMod] using bval
    have cz : C (i+1)=9+(9+carry B ((L+1)-(i+2)))%10 := by
      simpa only [b9,Nat.reduceMod] using ec
    have ports := nine_zero_small_ports _ _ _ bBit cBit cz small
    have clAfter : carry C (i+2)=0 := by
      have he := row_low C (i+1)
      simpa only [Nat.add_assoc,Nat.reduceAdd,hCl,ports.2.1,Nat.add_zero,Nat.reduceDiv] using he
    exact ⟨qlAfter,backSame,blAfter,clAfter,Or.inl ⟨k0,b9,ports.2.1,ports.1,ports.2.2⟩⟩
  · have b0 : B (i+1)=0 := by
      simpa only [k1,Nat.reduceAdd,Nat.reduceMod] using bval
    have bBackSmall : carry B ((L+1)-(i+2))<10 := by omega
    have cz : C (i+1)=carry B ((L+1)-(i+2)) := by
      simpa only [b0,Nat.zero_add,Nat.reduceMod,Nat.mod_eq_of_lt bBackSmall] using ec
    have cSmall : C (i+1)<10 := by omega
    have clAfter : carry C (i+2)=0 := by
      have he := row_low C (i+1)
      simpa only [Nat.add_assoc,Nat.reduceAdd,hCl,Nat.add_zero,
        Nat.div_eq_of_lt cSmall] using he
    exact ⟨qlAfter,backSame,blAfter,clAfter,Or.inr ⟨k1,b0,cz⟩⟩

#print axioms future_ten_nine_zero_low_entry
#print axioms future_nine_zero_next_low_support
end P196.Research.NineZeroLowFutureTransition
