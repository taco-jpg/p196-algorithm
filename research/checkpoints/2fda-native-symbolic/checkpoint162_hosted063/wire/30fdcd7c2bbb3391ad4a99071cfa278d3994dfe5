import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyFinalPGrowing
import P196.Actual196FiveFamilyFinalFRestriction

/-!
Standalone composition of the unchanged P growing history and F bit restriction.
The SAME actual F witness, complete map and all terminal ports are retained.
This module does not import the pending original E/S history suppliers.
No new obstruction or source-arithmetic proof is introduced.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_five_family_final_p_zero_f_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [7,8,6,9,4]) :
    ∃ e K n, Canonical (orbit 196 (t-1)) e K ∧ 9 ≤ K ∧ K+1 = L ∧ 10 ≤ L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ n < 2 ∧
      wordPrefix (columnSum e K) 5 = [16,10,14,4,0] ∧
      OverflowTail [8,6,9,4] (segment (columnSum e K) 1 4) 16 1 1 ∧
      DecimalDigits.carry (columnSum e K) 4 = 0 ∧
      DecimalDigits.carry (columnSum e K) 5 = 0 ∧
      DecimalDigits.carry (columnSum e K) (K-1) = 1 ∧
      DecimalDigits.carry (columnSum e K) (K-2) = 1 ∧
      DecimalDigits.carry (columnSum e K) (K-3) = 0 ∧
      DecimalDigits.carry (columnSum e K) (K-4) = 0 ∧
      DecimalDigits.carry (columnSum e K) (K-5) = n ∧
      SevenColumn.carry 0 n = 0 := by
  obtain ⟨e,K,c,dBit,n,he,hK,hKL,hw,hmap,ho,hc,hdBit,hn,hdc,
    hpF,htail,hlow4,hlow5,hupper1,hupper2,hupper3,hupper4,hupper5,hterminal⟩ :=
    actual_five_family_final_p_fixed_growing_history t L d hL hd hp
  obtain ⟨hc0,hd0,hK9⟩ := Actual196FiveFamilyFinalF.actual_final_f_bits_zero
    (t-1) K c dBit e hK hc hdBit hdc he hpF
  have hpFixed : wordPrefix (columnSum e K) 5 = [16,10,14,4,0] := by
    simpa only [hc0,hd0,Nat.mul_zero,Nat.add_zero] using hpF
  have hlower4 : DecimalDigits.carry (columnSum e K) 4 = 0 := by
    simpa only [hc0] using hlow4
  have hlower5 : DecimalDigits.carry (columnSum e K) 5 = 0 := by
    simpa only [hd0] using hlow5
  have hreverse3 : DecimalDigits.carry (columnSum e K) (K-3) = 0 := by
    simpa only [hc0] using hupper3
  have hreverse4 : DecimalDigits.carry (columnSum e K) (K-4) = 0 := by
    simpa only [hd0] using hupper4
  have hterminal0 : SevenColumn.carry 0 n = 0 := by
    simpa only [hd0,Nat.mul_zero] using hterminal
  exact ⟨e,K,n,he,hK9,hKL,by omega,hw,hmap,ho,hn,hpFixed,htail,
    hlower4,hlower5,hupper1,hupper2,hreverse3,hreverse4,hupper5,hterminal0⟩

end Actual196TwoFourteenOuterOneZero

#print axioms Actual196TwoFourteenOuterOneZero.actual_five_family_final_p_zero_f_history
