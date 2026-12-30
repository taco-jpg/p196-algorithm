import P196.Actual196SourceNineE8NinthNineContinuation

/-!
SOURCE_ONLY_NATIVE_PENDING.
The previous ninth-nine continuation forces P9=0. On the SAME preceding
growing A -> P map, the selected eighth-column bounds instead force A8=8
and then P9>=8. The extra source-width bound is derived by reflection and
the original AN+1=N equation. This excludes only the selected P8=9 branch.
-/
namespace Actual196SourceNineE8NinthNineObstruction

open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem selected_nine_parent_eight
    (x a b : Nat) (hx : x≤11) (ha : a≤1) (hb : b≤1)
    (hr : a=(x+b)/10) (he : 9=(x+1)%10+(10+a)%10) :
    x=8 ∧ a=0 := by
  have haCases : a=0 ∨ a=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;> omega

private theorem eight_delay_positive
    (x b : Nat) (hb : b≤1)
    (he : 0=x%10+(8+b)%10) : False := by
  have hbCases : b=0 ∨ b=1 := by omega
  rcases hbCases with rfl | rfl <;> omega

theorem selected_ninth_nine_impossible
    (A P K : Nat → Nat) (AN N H : Nat)
    (hA : Admissible AN A) (hP : Admissible N P)
    (hK : Admissible H K)
    (hAN : 9≤AN) (hN : 9≤N) (hH : 9≤H)
    (hwidth : AN+1=N)
    (hAg : DecimalDigits.carry A AN=1)
    (hPg : DecimalDigits.carry P N=1)
    (hAP : ∀ i, i<N → nextColumns A AN i=P i)
    (hPK : ∀ i, i<H → nextColumns P N i=K i)
    (hP0 : P 0=10) (hK0 : K 0=1)
    (hA7 : A 7=10) (hAlo8 : DecimalDigits.carry A 8=1)
    (hA8 : A 8≤11)
    (hP8 : P 8=9) (hK8 : K 8=9)
    (hPlo9 : DecimalDigits.carry P 9=0)
    (hPr8 : DecimalDigits.carry P (N-8)=0)
    (hKr8 : DecimalDigits.carry K (H-8)=0) : False := by
  have hA8lt : 8<AN := hAN
  obtain ⟨hN10,_hH10,_hPr9,_hKr9,hP9,_hK9,_hKr10,_hPlo10⟩ :=
    Actual196SourceNineE8NinthNineContinuation.selected_ninth_nine_continuation
      P K N H hP hK hN hH hPg hPK hP0 hK0 hP8 hK8 hPlo9 hPr8 hKr8
  have hN11 : 11≤N := by
    by_cases h : 11≤N
    · exact h
    · apply False.elim
      have hNeq : N=10 := by omega
      have hs := hP.2.2.2.1 0 (by omega)
      have hi : N-1-0=9 := by omega
      rw [hi,hP0,hP9] at hs
      omega
  have hAN10 : 10≤AN := by omega
  have hiA8 : AN-1-7=AN-8 := by omega
  have hiA9 : AN-1-8=AN-9 := by omega
  have hdelay7 := folded_delay_update A AN 7 (by omega) hA.2.2.2.1
  rw [hiA8,hA7] at hdelay7
  have hem8 := (hAP 8 (by omega)).symm.trans
    (folded_emission_overflow A AN 8 hA8lt hAg)
  rw [hP8,hAlo8,hdelay7] at hem8
  have hr8 := (folded_carry_transition A AN 8 hA8lt hA.2.2.2.1).2
  rw [hiA9] at hr8
  have hparent := selected_nine_parent_eight (A 8)
    (DecimalDigits.carry A (AN-8)) (DecimalDigits.carry A (AN-9))
    hA8 (carry_bounded A AN hA.2.2.1 (AN-8) (Nat.sub_le AN 8))
    (carry_bounded A AN hA.2.2.1 (AN-9) (Nat.sub_le AN 9)) hr8 hem8
  have hAlo9 : DecimalDigits.carry A 9=0 := by
    change (A 8+DecimalDigits.carry A 8)/10=0
    rw [hparent.1,hAlo8]
  have hdelay8 := folded_delay_update A AN 8 hA8lt hA.2.2.2.1
  rw [hiA9,hparent.1] at hdelay8
  have hem9 := (hAP 9 (by omega)).symm.trans
    (folded_emission_overflow A AN 9 (by omega) hAg)
  rw [hP9,hAlo9,Nat.add_zero,hdelay8] at hem9
  exact eight_delay_positive (A 9) (DecimalDigits.carry A (AN-9))
    (carry_bounded A AN hA.2.2.1 (AN-9) (Nat.sub_le AN 9)) hem9

#print axioms selected_ninth_nine_impossible

end Actual196SourceNineE8NinthNineObstruction
