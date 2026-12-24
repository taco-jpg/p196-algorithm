import P196.V3ProtectedFront.OriginalClockReach
import P196.V3ProtectedFront.RootClockPrefix

/-! Actual length-clock failure for the same eight finite original sources.
The reached pairword prefix is tied to originalValue by OriginalClockReach.
The generic actual-prefix criterion is applied to that ordinary orbit value,
then orbit_add restores the absolute source time. No earliest-event statement
or claim about arbitrary source parameters is made. -/
namespace V3ProtectedFront.OriginalClockLoss
open Agent120.Neutral
open V3ProtectedFront.Window
open V3ProtectedFront.OriginalClockReach
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem reachTime_even (c : Fin 2) (i : Fin 4) :
    reachTime c i%2=0 := by
  unfold reachTime
  split <;> omega

/-- At one of the nine transition indices from the selected reach time
through reach time plus eight, the original alternating length clock fails.
The source is the exact ordinary originalValue, not a saved continuation. -/
theorem original_clock_mismatch (c : Fin 2) (i : Fin 4) :
    ∃ t,t≤8 ∧
      DecimalQuantitativeMass.decimalLength
        (orbit 10 (SourceCapture.originalValue (neutral i) (outer i) (inner i) c)
          (reachTime c i+t+1)) ≠
      DecimalQuantitativeMass.decimalLength
        (orbit 10 (SourceCapture.originalValue (neutral i) (outer i) (inner i) c)
          (reachTime c i+t))+(reachTime c i+t)%2 := by
  have hN := MultiCounterJunction.NoGo.orbit_pos 10 (seed c i)
    (seed_positive c i) (reachTime c i)
  have hp := original_prefix_reached c i
  have h :
      ∃ t,t≤8 ∧
        DecimalQuantitativeMass.decimalLength
          (orbit 10 (orbit 10 (seed c i) (reachTime c i)) (t+1)) ≠
        DecimalQuantitativeMass.decimalLength
          (orbit 10 (orbit 10 (seed c i) (reachTime c i)) t)+t%2 := by
    by_cases hc : c.val=0
    · apply RootClockPrefix.ordinary_eight_nine_zero_clock_mismatch
        (orbit 10 (seed c i) (reachTime c i)) hN
      simpa only [targetPrefix,if_pos hc,List.length_cons,List.length_nil] using hp
    · apply RootClockPrefix.ordinary_eight_eight_clock_mismatch
        (orbit 10 (seed c i) (reachTime c i)) hN
      simpa only [targetPrefix,if_neg hc,List.length_cons,List.length_nil] using hp
  obtain ⟨t,ht,hm⟩ := h
  have hpar : (reachTime c i+t)%2=t%2 := by
    rw [Nat.add_mod,reachTime_even,Nat.zero_add,Nat.mod_mod]
  rw [←orbit_add 10 (seed c i) (reachTime c i) (t+1),
    ←orbit_add 10 (seed c i) (reachTime c i) t] at hm
  refine ⟨t,ht,?_⟩
  simpa only [Nat.add_assoc,hpar] using hm

/-- Absolute ordinary time form. c=0 has reach times442,442,530,618;
c=1 has reach times460,460,548,636. Only the four named stock choices
in OriginalClockReach are quantified. -/
theorem original_clock_loss (c : Fin 2) (i : Fin 4) :
    ∃ T,reachTime c i≤T ∧ T≤reachTime c i+8 ∧
      DecimalQuantitativeMass.decimalLength
        (orbit 10 (SourceCapture.originalValue (neutral i) (outer i) (inner i) c)
          (T+1)) ≠
      DecimalQuantitativeMass.decimalLength
        (orbit 10 (SourceCapture.originalValue (neutral i) (outer i) (inner i) c)
          T)+T%2 := by
  obtain ⟨t,ht,hm⟩ := original_clock_mismatch c i
  exact ⟨reachTime c i+t,by omega,by omega,hm⟩

#print axioms original_clock_mismatch
#print axioms original_clock_loss
end V3ProtectedFront.OriginalClockLoss
