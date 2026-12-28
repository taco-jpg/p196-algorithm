import P196.Foundations.LychrelDigitSums
namespace P196.Research.DoubleNineHighNextSupport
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


private def HighSupport (v y : Nat) : Prop :=
  (v=15 → y=8 ∨ y=17 ∨ y=18) ∧
  (v=16 → y=2 ∨ y=3 ∨ y=4 ∨ y=7 ∨ y=8 ∨ y=9 ∨ y=11 ∨ y=12 ∨ y=13 ∨ y=16 ∨ y=17 ∨ y=18) ∧
  (v=17 → y=1 ∨ y=2 ∨ y=3 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=15 ∨ y=16 ∨ y=17) ∧
  (v=18 → y=0 ∨ y=9)

private theorem finite_support15 : ∀ (y : Fin 19) (b c d : Fin 2),
    let k := (y.val+d.val)/10
    let x := (y.val+1)%10+(15+k)%10
    let z := (x+1)%10+(x+b.val)%10
    let w := 14%10+(14+(x+b.val)/10)%10
    w%10+(w+(z+c.val)/10)%10≤9 →
    (z+w/10)%10+(z+c.val)%10≤9 → y.val=8 ∨ y.val=17 ∨ y.val=18 := by
  dsimp only
  decide

private theorem finite_support16 : ∀ (y : Fin 19) (b c d : Fin 2),
    let k := (y.val+d.val)/10
    let x := (y.val+1)%10+(16+k)%10
    let z := (x+1)%10+(x+b.val)%10
    let w := 15%10+(15+(x+b.val)/10)%10
    w%10+(w+(z+c.val)/10)%10≤9 →
    (z+w/10)%10+(z+c.val)%10≤9 → y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by
  dsimp only
  decide

private theorem finite_support17 : ∀ (y : Fin 19) (b c d : Fin 2),
    let k := (y.val+d.val)/10
    let x := (y.val+1)%10+(17+k)%10
    let z := (x+1)%10+(x+b.val)%10
    let w := 16%10+(16+(x+b.val)/10)%10
    w%10+(w+(z+c.val)/10)%10≤9 →
    (z+w/10)%10+(z+c.val)%10≤9 → y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 := by
  dsimp only
  decide

private theorem finite_support18 : ∀ (y : Fin 19) (b c d : Fin 2),
    let k := (y.val+d.val)/10
    let x := (y.val+1)%10+(18+k)%10
    let z := (x+1)%10+(x+b.val)%10
    let w := 17%10+(17+(x+b.val)/10)%10
    w%10+(w+(z+c.val)/10)%10≤9 →
    (z+w/10)%10+(z+c.val)%10≤9 → y.val=0 ∨ y.val=9 := by
  dsimp only
  decide

private theorem lift_support (v y x z w k b c d : Nat)
    (hv : 15≤v ∧ v≤18) (hy : y≤18) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (hk : k=(y+d)/10) (hx : x=(y+1)%10+(v+k)%10)
    (hz : z=(x+1)%10+(x+b)%10)
    (hw : w=(v-1)%10+(v-1+(x+b)/10)%10)
    (hs0 : w%10+(w+(z+c)/10)%10≤9)
    (hs1 : (z+w/10)%10+(z+c)%10≤9) : HighSupport v y := by
  subst k x z w
  have cases : v=15 ∨ v=16 ∨ v=17 ∨ v=18 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · simpa [HighSupport] using finite_support15 ⟨y,Nat.lt_succ_of_le hy⟩
      ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ⟨d,Nat.lt_succ_of_le hd⟩ hs0 hs1
  · simpa [HighSupport] using finite_support16 ⟨y,Nat.lt_succ_of_le hy⟩
      ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ⟨d,Nat.lt_succ_of_le hd⟩ hs0 hs1
  · simpa [HighSupport] using finite_support17 ⟨y,Nat.lt_succ_of_le hy⟩
      ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ⟨d,Nat.lt_succ_of_le hd⟩ hs0 hs1
  · simpa [HighSupport] using finite_support18 ⟨y,Nat.lt_succ_of_le hy⟩
      ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ⟨d,Nat.lt_succ_of_le hd⟩ hs0 hs1

theorem future_high_one_low_next_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : 15≤q i ∧ q i≤18) (hql : carry q i=1)
    (hBi : nextColumns q L i+1=q i)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0) :
    carry q (i+1)=1 ∧ carry (nextColumns q L) (i+1)=1 ∧
    (q i=15 → q (i+1)=8 ∨ q (i+1)=17 ∨ q (i+1)=18) ∧
    (q i=16 → q (i+1)=2 ∨ q (i+1)=3 ∨ q (i+1)=4 ∨ q (i+1)=7 ∨ q (i+1)=8 ∨ q (i+1)=9 ∨
      q (i+1)=11 ∨ q (i+1)=12 ∨ q (i+1)=13 ∨ q (i+1)=16 ∨ q (i+1)=17 ∨ q (i+1)=18) ∧
    (q i=17 → q (i+1)=1 ∨ q (i+1)=2 ∨ q (i+1)=3 ∨ q (i+1)=6 ∨ q (i+1)=7 ∨ q (i+1)=8 ∨
      q (i+1)=10 ∨ q (i+1)=11 ∨ q (i+1)=12 ∨ q (i+1)=15 ∨ q (i+1)=16 ∨ q (i+1)=17) ∧
    (q i=18 → q (i+1)=0 ∨ q (i+1)=9) := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change B i+1=q i at hBi
  change carry B i=0 at hBl
  change carry C i=0 at hCl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have ql1 : carry q (i+1)=1 := by
    rw [row_low q i,hql]
    omega
  have bl1 : carry B (i+1)=1 := by
    rw [row_low B i,hBl,Nat.add_zero]
    omega
  have cl1 : carry C (i+1)=C i/10 := by rw [row_low C i,hCl,Nat.add_zero]
  have bi : B i=q i-1 := by omega
  have qh : carry q (L-(i+1))=(q (i+1)+carry q (L-(i+2)))/10 := by
    simpa only [Nat.add_assoc] using row_high q L (i+1) hq hi
  have be : B (i+1)=(q (i+1)+1)%10+(q i+carry q (L-(i+1)))%10 := by
    simpa only [B,ql1] using row_grow q L i hq hi hg
  have ce : C (i+1)=(B (i+1)+1)%10+(B (i+1)+carry B ((L+1)-(i+2)))%10 := by
    simpa only [C,Nat.add_assoc,bl1] using row_ng B (L+1) (i+1) hB (by omega) hB0
  have bh : carry B ((L+1)-(i+1))=(B (i+1)+carry B ((L+1)-(i+2)))/10 := by
    simpa only [Nat.add_assoc] using row_high B (L+1) (i+1) hB (by omega)
  have ch : carry C ((L+1)-(i+1))=(C (i+1)+carry C ((L+1)-(i+2)))/10 := by
    simpa only [Nat.add_assoc] using row_high C (L+1) (i+1) hC (by omega)
  have oldC : C i=(q i-1)%10+(q i-1+(B (i+1)+carry B ((L+1)-(i+2)))/10)%10 := by
    simpa only [C,hBl,Nat.add_zero,bi,bh] using row_ng B (L+1) i hB (by omega) hB0
  have small0 : C i%10+(C i+(C (i+1)+carry C ((L+1)-(i+2)))/10)%10≤9 := by
    have hs : nextColumns C (L+1) i≤9 := hsmall i (by omega)
    rw [row_ng C (L+1) i hC (by omega) hC0] at hs
    simpa only [hCl,Nat.add_zero,ch] using hs
  have small1 : (C (i+1)+C i/10)%10+(C (i+1)+carry C ((L+1)-(i+2)))%10≤9 := by
    have hs : nextColumns C (L+1) (i+1)≤9 := hsmall (i+1) (by omega)
    rw [row_ng C (L+1) (i+1) hC (by omega) hC0] at hs
    simpa only [Nat.add_assoc,cl1] using hs
  have result := lift_support (q i) (q (i+1)) (B (i+1)) (C (i+1)) (C i)
    (carry q (L-(i+1))) (carry B ((L+1)-(i+2))) (carry C ((L+1)-(i+2)))
    (carry q (L-(i+2))) hqi (hq.2.2.1 (i+1) hi)
    (row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _))
    (row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _))
    (row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)) qh be ce oldC small0 small1
  exact ⟨ql1,bl1,result⟩

#print axioms future_high_one_low_next_support
end P196.Research.DoubleNineHighNextSupport
