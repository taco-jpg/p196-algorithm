import P196.Direct196Overflow.AZeroElevenTrapEntrance
import P196.Direct196Overflow.AZeroActualFETrap

/-!
The SAME physical F/E columns supply the two-step entrance and the
finite carry meeting. This local result does not select orbit rows.
-/
namespace Direct196Overflow.AZeroElevenTailActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

/-- The literal follower11 tails cannot occur in a complete physical
successor pair with the supplied next E emission. -/
theorem physical_five_nine_tail_impossible
    (f e : Nat → Nat) (WF WE i : Nat)
    (hf : Admissible WF f) (he : Admissible WE e)
    (hwidth : WF ≤ WE) (hcut : 2*(i+2) ≤ WF)
    (hfg : carry f WF = 1) (heg : carry e WE = 0)
    (hmap : ∀ j, j < WF → nextColumns f WF j = e j)
    (hf5 : f i = 5) (hf9 : f (i+1) = 9)
    (he5 : e i = 5) (he15 : e (i+1) = 15)
    (he11 : nextColumns e WE (i+1) = 11) : False := by
  have hiF : i < WF := by omega
  have hiF' : i+1 < WF := by omega
  have hiE : i < WE := by omega
  have hiE' : i+1 < WE := by omega
  have hi2 : (i+1)+1 = i+2 := by omega
  have tf0 : Transition (actualState WF f i) 5 (actualState WF f (i+1)) := by
    simpa only [hf5] using AZeroFullColumns.actual_transition_full WF f hf i hiF
  have tf1 : Transition (actualState WF f (i+1)) 9 (actualState WF f (i+2)) := by
    simpa only [hi2,hf9] using
      AZeroFullColumns.actual_transition_full WF f hf (i+1) hiF'
  have te0 : Transition (actualState WE e i) 5 (actualState WE e (i+1)) := by
    simpa only [he5] using AZeroFullColumns.actual_transition_full WE e he i hiE
  have te1 : Transition (actualState WE e (i+1)) 15 (actualState WE e (i+2)) := by
    simpa only [hi2,he15] using
      AZeroFullColumns.actual_transition_full WE e he (i+1) hiE'
  have fe0 : emit (actualState WF f i) 5 (actualState WF f (i+1)).high = 5 := by
    simpa only [hf5,he5] using
      (AZeroFullColumns.actual_emit_full WF f hf i hiF).trans (hmap i hiF)
  have fe1 : emit (actualState WF f (i+1)) 9 (actualState WF f (i+2)).high = 15 := by
    simpa only [hi2,hf9,he15] using
      (AZeroFullColumns.actual_emit_full WF f hf (i+1) hiF').trans (hmap (i+1) hiF')
  have ee1 : emit (actualState WE e (i+1)) 15 (actualState WE e (i+2)).high = 11 := by
    simpa only [hi2,he15] using
      (AZeroFullColumns.actual_emit_full WE e he (i+1) hiE').trans he11
  have ht := AZeroElevenTrapEntrance.five_nine_five_fifteen_enters_trap
    (actualState WF f i) (actualState WF f (i+1)) (actualState WF f (i+2))
    (actualState WE e i) (actualState WE e (i+1)) (actualState WE e (i+2))
    hfg heg
    (carry_bounded f WF hf.2.2.1 i (by omega))
    (carry_bounded e WE he.2.2.1 i (by omega))
    tf0 tf1 te0 te1 fe0 fe1 ee1
  exact (AZeroActualFETrap.physical_successor_avoids_trap
    f e WF WE (i+2) hf he hwidth hcut hmap) ht

#print axioms physical_five_nine_tail_impossible
end Direct196Overflow.AZeroElevenTailActual
