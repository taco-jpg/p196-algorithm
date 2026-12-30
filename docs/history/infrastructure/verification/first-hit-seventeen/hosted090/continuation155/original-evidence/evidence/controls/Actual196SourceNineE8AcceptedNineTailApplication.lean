import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
Direct application of the independently checked zero-low nine-tail provider.
The SAME A -> P map, its retained width equation, and both supplied port cases
remain fixed. The imported tail theorem is reused without reproduction.
The original 841e source/custody remains separate and unresolved.
This new conditional application has not entered native verification.
-/
namespace Actual196SourceNineE8AcceptedNineTailApplication

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem source_nine_eighth_nine_reverse_zero
    (A P : Nat → Nat) (AN N : Nat)
    (hA : Admissible AN A) (hP : Admissible N P)
    (hAN : 8 ≤ AN) (hwidth : AN+1=N)
    (hAg : DecimalDigits.carry A AN=1)
    (hAP : ∀ i, i<N → nextColumns A AN i=P i)
    (hA6 : A 6=9) (hAlo6 : DecimalDigits.carry A 6=0)
    (hA7 : A 7=9) (hP7 : P 7=9) :
    DecimalDigits.carry P (N-7)=0 := by
  have hAlo7 : DecimalDigits.carry A 7=0 := by
    change (A 6+DecimalDigits.carry A 6)/10=0
    rw [hA6,hAlo6]
  have hindex : AN-1-6=AN-7 := by omega
  have hdelay : extended A AN (AN-7)=
      (9+DecimalDigits.carry A (AN-7))%10 := by
    simpa only [hindex,hA6,Nat.reduceAdd] using
      (folded_delay_update A AN 6 (by omega) hA.2.2.2.1)
  have hem := (hAP 7 (by omega)).symm.trans
    (folded_emission_overflow A AN 7 (by omega) hAg)
  rw [hP7,hA7,hAlo7,hdelay] at hem
  change (9 : Nat)=9+(9+DecimalDigits.carry A (AN-7))%10 at hem
  have hreverseBound :=
    DecimalDigits.carry_bounded A AN hA.2.2.1 (AN-7) (Nat.sub_le AN 7)
  have hreverse : DecimalDigits.carry A (AN-7)=1 := by omega
  have hzero :=
    P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
      A P AN N 6 hA hP hwidth.symm (by omega) hAg hAP hA6 hAlo7 hreverse
  simpa only [Nat.reduceAdd] using hzero

theorem source_nine_eighth_zero_from_correlated_cases
    (B A P : Nat → Nat) (AN N beta : Nat)
    (hA : Admissible AN A) (hP : Admissible N P)
    (hAN : 8 ≤ AN) (hwidth : AN+1=N)
    (hAg : DecimalDigits.carry A AN=1)
    (hAP : ∀ i, i<N → nextColumns A AN i=P i)
    (hA6 : A 6=9) (hAlo6 : DecimalDigits.carry A 6=0)
    (hPcases :
      (P 7=0 ∧ DecimalDigits.carry P (N-7)=0) ∨
      (P 7=9 ∧ DecimalDigits.carry P (N-7)=1))
    (hAcases :
      (A 7=10 ∧ DecimalDigits.carry A 8=1 ∧ P 7=0 ∧ B 7=1+9*beta) ∨
      (A 7=9 ∧ DecimalDigits.carry A 8=0 ∧ P 7=9 ∧ B 7=9*beta)) :
    P 7=0 ∧ DecimalDigits.carry P (N-7)=0 ∧
      A 7=10 ∧ DecimalDigits.carry A 8=1 ∧ B 7=1+9*beta := by
  rcases hPcases with ⟨hPzero,hReverseZero⟩ | ⟨hPnine,hReverseOne⟩
  · rcases hAcases with ⟨hAten,hAlower,_hPzero,hB⟩ | ⟨_hAnine,_hAlower,hPnine,_hB⟩
    · exact ⟨hPzero,hReverseZero,hAten,hAlower,hB⟩
    · omega
  · have hAnine : A 7=9 := by
      rcases hAcases with ⟨_hAten,_hAlower,hPzero,_hB⟩ | ⟨hAnine,_hAlower,_hPnine,_hB⟩
      · omega
      · exact hAnine
    have hzero := source_nine_eighth_nine_reverse_zero
      A P AN N hA hP hAN hwidth hAg hAP hA6 hAlo6 hAnine hPnine
    omega

#print axioms source_nine_eighth_nine_reverse_zero
#print axioms source_nine_eighth_zero_from_correlated_cases

end Actual196SourceNineE8AcceptedNineTailApplication
