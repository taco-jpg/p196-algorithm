import P196.UniformCapLeftTailDynamics.Phase7ThirdTail
import P196.UniformLeftTemporal.SecondTail

/-! A missing third-column coherence condition for the explicit two-tail
excursion. Two complete physical edges share the entire phase8 word. The
displayed phase8 suffix contains three coefficients; no width2 statement
is asserted. The existing second-tail extraction is imported unchanged. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- At physical phase8, a small actual third source coefficient gives the
exact next penultimate coefficient. Both prefixes remain arbitrary. -/
theorem phase8_second_of_small_third (Q R : List Nat) (w z x : Nat)
    (hw : w≤5)
    (h : Accept (leftFrame (tableFrame 8) 0 8 16)
      (Q++[w,8,8,8,8]) (R++[z,x,16,16])) :
    z=8+w := by
  have hf : Shape (tableFrame 8) := table_shape 8 (by decide)
  have hQ : bounded Q := by
    intro a ha
    exact h.1 a (List.mem_append_left _ ha)
  have hk := exit_bound Q (tableFrame 8).lowIn hf.lowIn hQ
  have hr : ∀ a, a≤1 → (8+a)/10=0 := by
    intro a ha
    omega
  have hs := N76UniformLeftTemporal.accepted_left_second_tail
    (tableFrame 8) true false Q R 8 0 8 w 8 8 z x
    hf (by decide) hr (by decide)
    (by decide +kernel) (by decide +kernel) h
  change z=(8+(w+exitCarry Q (tableFrame 8).lowIn)/10)%10+
    (w+(8+(8+0)/10)/10)%10 at hs
  omega

/-- The phase7 and phase8 accepted windows retain the same entire middle
word. Their actual prefix carry determines the phase9 penultimate value. -/
theorem phase7_8_penultimate (P Q R : List Nat) (w z x : Nat)
    (h7 : Accept (leftFrame (tableFrame 7) 0 4 8)
      (P++[2,4,4,4]) (Q++[w,8,8,8,8]))
    (h8 : Accept (leftFrame (tableFrame 8) 0 8 16)
      (Q++[w,8,8,8,8]) (R++[z,x,16,16])) :
    z=12+exitCarry P (tableFrame 7).lowIn ∧ (z=12 ∨ z=13) := by
  have hthird := phase7_third_tail P Q w h7
  have hw : w≤5 := by rcases hthird.2 with hw | hw <;> omega
  have hz := phase8_second_of_small_third Q R w z x hw h8
  constructor
  · omega
  · rcases hthird.2 with hw | hw <;> omega

/-- The published relaxed suffix sequence cannot be completed by two
actual edges with the displayed phase8 third coefficient. -/
theorem phase7_8_excludes_penultimate16 (P Q R : List Nat) (w x : Nat)
    (h7 : Accept (leftFrame (tableFrame 7) 0 4 8)
      (P++[2,4,4,4]) (Q++[w,8,8,8,8]))
    (h8 : Accept (leftFrame (tableFrame 8) 0 8 16)
      (Q++[w,8,8,8,8]) (R++[16,x,16,16])) : False := by
  have hz := (phase7_8_penultimate P Q R w 16 x h7 h8).2
  omega

/-- The same necessary restriction on the original228 returning-cap
interface. The phase8 decomposition explicitly supplies width at least3. -/
theorem returning_left_phase7_8_penultimate (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (P7 P8 P9 : List Nat) (w z x : Nat)
    (hs7 : Q 7=P7++[2,4])
    (hs8 : Q 8=P8++[w,8,8])
    (hs9 : Q 9=P9++[z,x]) :
    z=12+exitCarry P7 (tableFrame 7).lowIn ∧ (z=12 ∨ z=13) := by
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  change Accept (leftFrame (tableFrame 7) 0 4 8)
    (Q 7++[4,4]) (Q 8++[8,8]) at h7
  change Accept (leftFrame (tableFrame 8) 0 8 16)
    (Q 8++[8,8]) (Q 9++[16,16]) at h8
  rw [hs7,hs8] at h7
  rw [hs8,hs9] at h8
  have he7 : Accept (leftFrame (tableFrame 7) 0 4 8)
      (P7++[2,4,4,4]) (P8++[w,8,8,8,8]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7
  have he8 : Accept (leftFrame (tableFrame 8) 0 8 16)
      (P8++[w,8,8,8,8]) (P9++[z,x,16,16]) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h8
  exact phase7_8_penultimate P7 P8 P9 w z x he7 he8

#print axioms phase8_second_of_small_third
#print axioms phase7_8_penultimate
#print axioms phase7_8_excludes_penultimate16
#print axioms returning_left_phase7_8_penultimate

end UniformCapLeftTailDynamics
