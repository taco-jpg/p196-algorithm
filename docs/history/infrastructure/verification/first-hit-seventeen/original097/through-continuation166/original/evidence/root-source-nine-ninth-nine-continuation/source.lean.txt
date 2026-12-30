import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
Continue the remaining P8=9 branch of the selected ninth port on the SAME
growing P -> K map. Width-ten bounds are derived from the two supplied heads
and reflection. This is a conditional branch restriction, not its exclusion.
No enumeration or actual first-hit entrance is asserted.
-/
namespace Actual196SourceNineE8NinthNineContinuation

open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem zero_reverse_nine_bit
    (b : Nat) (hb : b≤1) (h : 0=(9+b)/10) : b=0 := by
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hbCases with rfl | rfl
  · rfl
  · omega

private theorem nine_delay_low_zero_exit
    (x y a b : Nat) (ha : a≤1) (hb : b≤1)
    (hx : 0=(x+a)/10) (hy : 0=(y+b)/10)
    (he : y=x%10+9) :
    x=0 ∧ y=9 ∧ b=0 := by
  have haCases : a=0 ∨ a=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;> omega

private theorem width_ten_of_outer_difference
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hL : 9≤L) (hne : q 0≠q 8) : 10≤L := by
  by_cases h : 10≤L
  · exact h
  · have heq : L=9 := by omega
    have hs := hq.2.2.2.1 0 (by omega)
    have hi : L-1-0=8 := by omega
    rw [hi] at hs
    exact False.elim (hne hs)

theorem selected_ninth_nine_continuation
    (P K : Nat → Nat) (N H : Nat)
    (hP : Admissible N P) (hK : Admissible H K)
    (hN : 9≤N) (hH : 9≤H)
    (hPg : DecimalDigits.carry P N=1)
    (hPK : ∀ i, i<H → nextColumns P N i=K i)
    (hP0 : P 0=10) (hK0 : K 0=1)
    (hP8 : P 8=9) (hK8 : K 8=9)
    (hPlo9 : DecimalDigits.carry P 9=0)
    (hPr8 : DecimalDigits.carry P (N-8)=0)
    (hKr8 : DecimalDigits.carry K (H-8)=0) :
    10≤N ∧ 10≤H ∧
    DecimalDigits.carry P (N-9)=0 ∧
    DecimalDigits.carry K (H-9)=0 ∧
    P 9=0 ∧ K 9=9 ∧
    DecimalDigits.carry K (H-10)=0 ∧
    DecimalDigits.carry P 10=0 := by
  have hN10 : 10≤N := width_ten_of_outer_difference P N hP hN (by
    intro he
    exact (by decide : (10 : Nat)≠9) (hP0.symm.trans (he.trans hP8)))
  have hH10 : 10≤H := width_ten_of_outer_difference K H hK hH (by
    intro he
    exact (by decide : (1 : Nat)≠9) (hK0.symm.trans (he.trans hK8)))
  have hiP9 : N-1-8=N-9 := by omega
  have hiK9 : H-1-8=H-9 := by omega
  have hiP10 : N-1-9=N-10 := by omega
  have hiK10 : H-1-9=H-10 := by omega
  have hpb9 := carry_bounded P N hP.2.2.1 (N-9) (Nat.sub_le N 9)
  have hkb9 := carry_bounded K H hK.2.2.1 (H-9) (Nat.sub_le H 9)
  have hpt8 := (folded_carry_transition P N 8 (by omega) hP.2.2.2.1).2
  rw [hiP9,hPr8,hP8] at hpt8
  have hkt8 := (folded_carry_transition K H 8 (by omega) hK.2.2.2.1).2
  rw [hiK9,hKr8,hK8] at hkt8
  have hPr9 : DecimalDigits.carry P (N-9)=0 :=
    zero_reverse_nine_bit _ hpb9 hpt8
  have hKr9 : DecimalDigits.carry K (H-9)=0 :=
    zero_reverse_nine_bit _ hkb9 hkt8
  have hdelay : extended P N (N-9)=9 := by
    have he := folded_delay_update P N 8 (by omega) hP.2.2.2.1
    rw [hiP9,hP8,hPr9] at he
    exact he
  have hem := (hPK 9 (by omega)).symm.trans
    (folded_emission_overflow P N 9 (by omega) hPg)
  rw [hPlo9,Nat.add_zero,hdelay] at hem
  have hpt9 := (folded_carry_transition P N 9 (by omega) hP.2.2.2.1).2
  rw [hiP10,hPr9] at hpt9
  have hkt9 := (folded_carry_transition K H 9 (by omega) hK.2.2.2.1).2
  rw [hiK10,hKr9] at hkt9
  have hexit := nine_delay_low_zero_exit (P 9) (K 9)
    (DecimalDigits.carry P (N-10)) (DecimalDigits.carry K (H-10))
    (carry_bounded P N hP.2.2.1 (N-10) (Nat.sub_le N 10))
    (carry_bounded K H hK.2.2.1 (H-10) (Nat.sub_le H 10))
    hpt9 hkt9 hem
  have hPlo10 : DecimalDigits.carry P 10=0 := by
    change (P 9+DecimalDigits.carry P 9)/10=0
    rw [hexit.1,hPlo9]
  exact ⟨hN10,hH10,hPr9,hKr9,hexit.1,hexit.2.1,hexit.2.2,hPlo10⟩

#print axioms selected_ninth_nine_continuation

end Actual196SourceNineE8NinthNineContinuation
