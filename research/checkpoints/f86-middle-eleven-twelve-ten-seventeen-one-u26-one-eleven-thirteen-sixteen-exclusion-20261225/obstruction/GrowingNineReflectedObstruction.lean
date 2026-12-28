import P196.Foundations.LychrelDigitSums
namespace P196.Research.GrowingNineReflectedObstruction
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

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

theorem growing_nine_reflected_impossible (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hiP : i+1<W) (hiU : i+1<L)
    (hg : carry P W=1) (hcU : carry U L=0)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hp : P i=9) (hpl : carry P (i+1)=0)
    (hph : carry P (W-(i+1))=1)
    (hul : carry U (i+1)=1) (huh : carry U (L-(i+1))=1)
    (hth : carry (nextColumns U L) (L-(i+1))=1) : False := by
  have ue : U (i+1)=P (i+1)%10 := by
    simpa only [hPU (i+1) (Nat.lt.step hiP),hp,hpl,hph,Nat.add_zero] using
      row_grow P W i hP hiP hg
  have us : U (i+1)<10 := by rw [ue]; exact Nat.mod_lt _ (by decide : 0<10)
  have ub := row_bit U L (L-((i+1)+1)) hU (Nat.sub_le L ((i+1)+1))
  have uh := row_high U L (i+1) hU hiU
  rw [huh] at uh
  have ueq : U (i+1)=9 := by omega
  have unext : carry U (L-((i+1)+1))=1 := by rw [ueq] at uh; omega
  have teq : nextColumns U L (i+1)=0 := by
    simpa only [ueq,hul,unext] using row_ng U L (i+1) hU hiU hcU
  have tb := row_bit (nextColumns U L) L (L-((i+1)+1)) hT (Nat.sub_le L ((i+1)+1))
  have th := row_high (nextColumns U L) L (i+1) hT hiU
  rw [hth,teq,Nat.zero_add] at th
  omega

#print axioms growing_nine_reflected_impossible
end P196.Research.GrowingNineReflectedObstruction
