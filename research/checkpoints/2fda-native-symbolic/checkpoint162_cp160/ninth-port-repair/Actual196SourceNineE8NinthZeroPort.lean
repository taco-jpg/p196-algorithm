import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
A new ninth-column restriction on the SAME selected B -> A -> P -> K maps.
The extra B -> A equation bounds A8 and is essential: P7=0 and its earlier
reverse carry alone do not determine the next reverse carry.
No exploratory census, original first-hit entrance, or global exclusion is used.
-/
namespace Actual196SourceNineE8NinthZeroPort

open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem selected_delay_bound (b d : Nat) (hb : b<2) (hd : d≤1) :
    (1+9*b+d)%10≤2 := by
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hbCases with rfl | rfl <;> omega

private theorem ten_bit_residue (a : Nat) (ha : a≤1) :
    (10+a)%10=a := by
  omega

private theorem bounded_source_next_output (x a : Nat)
    (hx : x≤11) (ha : a≤1) :
    (x+1)%10+(x+a)/10≤9 := by
  omega

private theorem zero_reverse_from_next (y k r b c : Nat)
    (hy : y≤9) (hb : b≤1)
    (hr : r=(y+b)/10)
    (hk : k=y%10+r)
    (hback : 0=(k+c)/10) :
    r=0 ∧ k=y := by
  have hymod : y%10=y := Nat.mod_eq_of_lt (by omega)
  rw [hymod] at hk
  have hrzero : r=0 := by omega
  exact ⟨hrzero,by omega⟩

theorem selected_ninth_zero_port
    (B A P K : Nat → Nat) (BN AN N H beta : Nat)
    (hB : Admissible BN B) (hA : Admissible AN A)
    (hP : Admissible N P) (hK : Admissible H K)
    (hBN : 9≤BN) (hAN : 9≤AN) (hN : 9≤N) (hH : 9≤H)
    (hbeta : beta<2)
    (hBg : DecimalDigits.carry B BN=1)
    (hAg : DecimalDigits.carry A AN=1)
    (hPg : DecimalDigits.carry P N=1)
    (hBA : ∀ i, i<AN → nextColumns B BN i=A i)
    (hAP : ∀ i, i<N → nextColumns A AN i=P i)
    (hPK : ∀ i, i<H → nextColumns P N i=K i)
    (hB7 : B 7=1+9*beta)
    (hA7 : A 7=10) (hAlo8 : DecimalDigits.carry A 8=1)
    (hP7 : P 7=0)
    (hKreverse8 : DecimalDigits.carry K (H-8)=0) :
    A 8≤11 ∧ P 8≤9 ∧ DecimalDigits.carry P (N-8)=0 ∧
      K 8=P 8 ∧ DecimalDigits.carry P 9=0 := by
  have hiB : BN-1-7=BN-8 := by omega
  have hiA : AN-1-7=AN-8 := by omega
  have hiP : N-1-7=N-8 := by omega
  have hiA9 : AN-1-8=AN-9 := by omega
  have hiP9 : N-1-8=N-9 := by omega
  have hiK9 : H-1-8=H-9 := by omega
  have hbr := carry_bounded B BN hB.2.2.1 (BN-8) (Nat.sub_le BN 8)
  have har := carry_bounded A AN hA.2.2.1 (AN-8) (Nat.sub_le AN 8)
  have har9 := carry_bounded A AN hA.2.2.1 (AN-9) (Nat.sub_le AN 9)
  have hpr := carry_bounded P N hP.2.2.1 (N-8) (Nat.sub_le N 8)
  have hpr9 := carry_bounded P N hP.2.2.1 (N-9) (Nat.sub_le N 9)
  have hBdelay := folded_delay_update B BN 7 (by omega) hB.2.2.2.1
  rw [hiB,hB7] at hBdelay
  have hAemit := (hBA 8 (by omega)).symm.trans
    (folded_emission_overflow B BN 8 (by omega) hBg)
  rw [hBdelay] at hAemit
  have hdelayBound :=
    selected_delay_bound beta (DecimalDigits.carry B (BN-8)) hbeta hbr
  have hleftBound := Nat.mod_lt (B 8+DecimalDigits.carry B 8)
    (by decide : 0<10)
  have hA8 : A 8≤11 := by omega

  have hAdelay : extended A AN (AN-8)=DecimalDigits.carry A (AN-8) := by
    have heq := folded_delay_update A AN 7 (by omega) hA.2.2.2.1
    rw [hiA,hA7] at heq
    exact heq.trans (ten_bit_residue _ har)
  have hPemit := (hAP 8 (by omega)).symm.trans
    (folded_emission_overflow A AN 8 (by omega) hAg)
  rw [hAlo8,hAdelay] at hPemit
  have hAreverse := (folded_carry_transition A AN 8
    (by omega) hA.2.2.2.1).2
  rw [hiA9] at hAreverse
  have hP8 : P 8≤9 := by
    rw [hPemit,hAreverse]
    exact bounded_source_next_output (A 8) (DecimalDigits.carry A (AN-9))
      hA8 har9

  have hPlo7 := carry_bounded P N hP.2.2.1 7 (by omega)
  have hPlo8 : DecimalDigits.carry P 8=0 := by
    change (P 7+DecimalDigits.carry P 7)/10=0
    rw [hP7]
    omega
  have hPdelay : extended P N (N-8)=DecimalDigits.carry P (N-8) := by
    have heq := folded_delay_update P N 7 (by omega) hP.2.2.2.1
    rw [hiP,hP7,Nat.zero_add] at heq
    exact heq.trans (Nat.mod_eq_of_lt (by omega))
  have hKemit := (hPK 8 (by omega)).symm.trans
    (folded_emission_overflow P N 8 (by omega) hPg)
  rw [hPlo8,Nat.add_zero,hPdelay] at hKemit
  have hPreverse := (folded_carry_transition P N 8
    (by omega) hP.2.2.2.1).2
  rw [hiP9] at hPreverse
  have hKreverse := (folded_carry_transition K H 8
    (by omega) hK.2.2.2.1).2
  rw [hiK9,hKreverse8] at hKreverse
  have hz := zero_reverse_from_next (P 8) (K 8)
    (DecimalDigits.carry P (N-8)) (DecimalDigits.carry P (N-9))
    (DecimalDigits.carry K (H-9)) hP8 hpr9 hPreverse hKemit hKreverse
  have hPlo9 : DecimalDigits.carry P 9=0 := by
    change (P 8+DecimalDigits.carry P 8)/10=0
    rw [hPlo8,Nat.add_zero]
    omega
  exact ⟨hA8,hP8,hz.1,hz.2,hPlo9⟩

#print axioms selected_ninth_zero_port

end Actual196SourceNineE8NinthZeroPort
