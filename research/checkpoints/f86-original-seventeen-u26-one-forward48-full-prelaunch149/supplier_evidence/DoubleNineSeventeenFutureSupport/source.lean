import P196.Foundations.LychrelDigitSums
namespace P196.Research.DoubleNineSeventeenFutureSupport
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


private def NextSupport (y x : Nat) : Prop :=
    (y=1 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=10 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18) ∧
    (x=9 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17)

private theorem finite_support : ∀ (y : Fin 19) (b c d : Fin 2),
    let k := (y.val+d.val)/10
    let x := (y.val+1)%10+(17+k)%10
    let z := x%10+(x+b.val)%10
    (x+b.val)/10=1 → (z+c.val)/10=1 →
    z%10+(z+c.val)%10≤9 → NextSupport y.val x := by
  unfold NextSupport
  dsimp only
  decide

private theorem lift_support (y x z k b c d : Nat)
    (hy : y≤18) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (hk : k=(y+d)/10) (hx : x=(y+1)%10+(17+k)%10)
    (hz : z=x%10+(x+b)%10) (hbx : (x+b)/10=1)
    (hcz : (z+c)/10=1) (hsmall : z%10+(z+c)%10≤9) : NextSupport y x := by
  subst k x z
  exact finite_support ⟨y,Nat.lt_succ_of_le hy⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ ⟨d,Nat.lt_succ_of_le hd⟩ hbx hcz hsmall

theorem future_double_nine_seventeen_next_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=17) (hql : carry q i=0)
    (hBi : nextColumns q L i=9)
    (hCi : nextColumns (nextColumns q L) (L+1) i=9)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0)
    (hBh : carry (nextColumns q L) ((L+1)-(i+1))=1)
    (hCh : carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1) :
    carry q (i+1)=1 ∧
    carry (nextColumns q L) (i+1)=0 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0 ∧
    (q (i+1)=1 ∨ q (i+1)=6 ∨ q (i+1)=7 ∨ q (i+1)=8 ∨ q (i+1)=10 ∨
      q (i+1)=15 ∨ q (i+1)=16 ∨ q (i+1)=17 ∨ q (i+1)=18) ∧
    (nextColumns q L (i+1)=9 ∨ nextColumns q L (i+1)=14 ∨ nextColumns q L (i+1)=15 ∨
      nextColumns q L (i+1)=16 ∨ nextColumns q L (i+1)=17) := by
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
  have ql1 : carry q (i+1)=1 := by rw [row_low q i,hqi,hql]
  have bl1 : carry B (i+1)=0 := by rw [row_low B i,hBi,hBl]
  have cl1 : carry C (i+1)=0 := by rw [row_low C i,hCi,hCl]
  have qh : carry q (L-(i+1))=(q (i+1)+carry q (L-(i+2)))/10 := by
    simpa only [Nat.add_assoc] using row_high q L (i+1) hq hi
  have be : B (i+1)=(q (i+1)+1)%10+(17+carry q (L-(i+1)))%10 := by
    simpa only [B,ql1,hqi] using row_grow q L i hq hi hg
  have ce : C (i+1)=B (i+1)%10+(B (i+1)+carry B ((L+1)-(i+2)))%10 := by
    simpa only [C,Nat.add_assoc,bl1,Nat.add_zero] using row_ng B (L+1) (i+1) hB (by omega) hB0
  have bh : (B (i+1)+carry B ((L+1)-(i+2)))/10=1 := by
    simpa only [Nat.add_assoc,hBh] using (row_high B (L+1) (i+1) hB (by omega)).symm
  have ch : (C (i+1)+carry C ((L+1)-(i+2)))/10=1 := by
    simpa only [Nat.add_assoc,hCh] using (row_high C (L+1) (i+1) hC (by omega)).symm
  have small : C (i+1)%10+(C (i+1)+carry C ((L+1)-(i+2)))%10≤9 := by
    have hs : nextColumns C (L+1) (i+1)≤9 := hsmall (i+1) (by omega)
    rw [row_ng C (L+1) (i+1) hC (by omega) hC0] at hs
    simpa only [Nat.add_assoc,cl1,Nat.add_zero] using hs
  have result := lift_support (q (i+1)) (B (i+1)) (C (i+1)) (carry q (L-(i+1)))
    (carry B ((L+1)-(i+2))) (carry C ((L+1)-(i+2))) (carry q (L-(i+2)))
    (hq.2.2.1 (i+1) hi)
    (row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _))
    (row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _))
    (row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)) qh be ce bh ch small
  exact ⟨ql1,bl1,cl1,result.1,result.2⟩

#print axioms future_double_nine_seventeen_next_support
end P196.Research.DoubleNineSeventeenFutureSupport
