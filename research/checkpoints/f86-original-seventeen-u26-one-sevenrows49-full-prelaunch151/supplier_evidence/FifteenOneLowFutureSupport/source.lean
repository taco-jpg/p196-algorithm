import P196.Foundations.LychrelDigitSums
namespace P196.Research.FifteenOneLowFutureSupport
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


private theorem old_small (e f w : Nat) (he : e≤1) (hf : f≤1)
    (hw : w=4+(14+e)%10) (hs : w%10+(w+f)%10≤9) :
    e=1 ∧ f=1 ∧ w=9 := by
  have ce : e=0 ∨ e=1 := by omega
  have cf : f=0 ∨ f=1 := by omega
  rcases ce with rfl | rfl <;> rcases cf with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hw <;> subst w <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hs <;> omega

private theorem next_large (x z b c : Nat) (hx : x≤15) (hb : b≤1) (hc : c≤1)
    (ex : (x+b)/10=1) (ez : (z+c)/10=1)
    (hz : z=(x+1)%10+(x+b)%10) : x=14 ∨ x=15 := by
  have lower : 9≤x := by omega
  by_cases hx9 : x=9
  · have b1 : b=1 := by omega
    rw [hx9,b1] at hz
    have z0 : z=0 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hz
    omega
  · have q1 : (x+1)/10=1 := by omega
    have m1 := Nat.mod_add_div (x+1) 10
    have m2 := Nat.mod_add_div (x+b) 10
    omega

private theorem output_bound (y x k : Nat) (hk : k≤1)
    (hx : x=(y+1)%10+(15+k)%10) : x≤15 := by
  have hm := Nat.mod_lt (y+1) (by decide : 0<10)
  have cases : k=0 ∨ k=1 := by omega
  rcases cases with rfl | rfl <;> simp only [Nat.reduceAdd,Nat.reduceMod] at hx <;> omega

private theorem incoming_support (y x k d : Nat) (hy : y≤18) (hd : d≤1)
    (hk : k=(y+d)/10) (hx : x=(y+1)%10+(15+k)%10)
    (hxs : x=14 ∨ x=15) : y=8 ∨ y=17 ∨ y=18 := by
  have kb : k≤1 := by omega
  have cases : k=0 ∨ k=1 := by omega
  rcases cases with rfl | rfl <;> rcases hxs with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hx <;> omega

theorem future_fifteen_one_low_next_support
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hi : i+1<L) (hqi : q i=15) (hql : carry q i=1)
    (hBi : nextColumns q L i=14)
    (hBl : carry (nextColumns q L) i=0)
    (hCl : carry (nextColumns (nextColumns q L) (L+1)) i=0) :
    carry q (i+1)=1 ∧ carry (nextColumns q L) (i+1)=1 ∧
    nextColumns (nextColumns q L) (L+1) i=9 ∧
    carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0 ∧
    carry (nextColumns q L) ((L+1)-(i+1))=1 ∧
    carry (nextColumns (nextColumns q L) (L+1)) ((L+1)-(i+1))=1 ∧
    (nextColumns q L (i+1)=14 ∨ nextColumns q L (i+1)=15) ∧
    (q (i+1)=8 ∨ q (i+1)=17 ∨ q (i+1)=18) := by
  let B := nextColumns q L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change carry B (L+1)=0 at hB0
  change carry C (L+1)=0 at hC0
  change B i=14 at hBi
  change carry B i=0 at hBl
  change carry C i=0 at hCl
  have hC : Admissible (L+1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L+1) hB
  have ql1 : carry q (i+1)=1 := by rw [row_low q i,hqi,hql]
  have bl1 : carry B (i+1)=1 := by rw [row_low B i,hBi,hBl]
  have ci : C i=4+(14+carry B ((L+1)-(i+1)))%10 := by
    simpa only [C,hBi,hBl,Nat.reduceAdd,Nat.reduceMod] using row_ng B (L+1) i hB (by omega) hB0
  have small0 : C i%10+(C i+carry C ((L+1)-(i+1)))%10≤9 := by
    have hs : nextColumns C (L+1) i≤9 := hsmall i (by omega)
    rw [row_ng C (L+1) i hC (by omega) hC0] at hs
    simpa only [hCl,Nat.add_zero] using hs
  obtain ⟨bh,ch,c9⟩ := old_small (carry B ((L+1)-(i+1)))
    (carry C ((L+1)-(i+1))) (C i)
    (row_bit B (L+1) ((L+1)-(i+1)) hB (Nat.sub_le _ _))
    (row_bit C (L+1) ((L+1)-(i+1)) hC (Nat.sub_le _ _)) ci small0
  have cl1 : carry C (i+1)=0 := by rw [row_low C i,c9,hCl]
  have qh : carry q (L-(i+1))=(q (i+1)+carry q (L-(i+2)))/10 := by
    simpa only [Nat.add_assoc] using row_high q L (i+1) hq hi
  have be : B (i+1)=(q (i+1)+1)%10+(15+carry q (L-(i+1)))%10 := by
    simpa only [B,ql1,hqi] using row_grow q L i hq hi hg
  have ce : C (i+1)=(B (i+1)+1)%10+(B (i+1)+carry B ((L+1)-(i+2)))%10 := by
    simpa only [C,Nat.add_assoc,bl1] using row_ng B (L+1) (i+1) hB (by omega) hB0
  have bh1 : (B (i+1)+carry B ((L+1)-(i+2)))/10=1 := by
    simpa only [Nat.add_assoc,bh] using (row_high B (L+1) (i+1) hB (by omega)).symm
  have ch1 : (C (i+1)+carry C ((L+1)-(i+2)))/10=1 := by
    simpa only [Nat.add_assoc,ch] using (row_high C (L+1) (i+1) hC (by omega)).symm
  have bs := next_large (B (i+1)) (C (i+1))
    (carry B ((L+1)-(i+2))) (carry C ((L+1)-(i+2)))
    (output_bound _ _ _ (row_bit q L (L-(i+1)) hq (Nat.sub_le _ _)) be)
    (row_bit B (L+1) ((L+1)-(i+2)) hB (Nat.sub_le _ _))
    (row_bit C (L+1) ((L+1)-(i+2)) hC (Nat.sub_le _ _)) bh1 ch1 ce
  have qs := incoming_support (q (i+1)) (B (i+1)) (carry q (L-(i+1)))
    (carry q (L-(i+2))) (hq.2.2.1 (i+1) hi)
    (row_bit q L (L-(i+2)) hq (Nat.sub_le _ _)) qh be bs
  exact ⟨ql1,bl1,c9,cl1,bh,ch,bs,qs⟩

#print axioms future_fifteen_one_low_next_support
end P196.Research.FifteenOneLowFutureSupport
