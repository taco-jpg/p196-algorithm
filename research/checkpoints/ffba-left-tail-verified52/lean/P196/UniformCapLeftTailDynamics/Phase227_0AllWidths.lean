import P196.UniformCapLeftTailDynamics.Phase227FourthTail
import P196.UniformCapLeftTailDynamics.Phase0ThirdTail

/-! The retained coherent triple loop cannot cross the original closing
edge as complete physical caps. All widths compatible with the displayed
three-cell suffixes are covered; no fourth-cell premise is added. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 1000000

/-- The two full accepted windows share the complete middle cap. The
incoming closing edge forces its fourth coefficient to1 or2, while the
outgoing phase-zero edge forces that same coefficient to0. -/
theorem phase227_0_triple_trace_rejected (P Q R : List Nat)
    (h227 : Accept (leftFrame (tableFrame 75) 1 1 2)
      (P++[10,12,12,10,10]) (Q++[6,6,2,2,2]))
    (h0 : Accept (leftFrame (tableFrame 0) 0 2 4)
      (Q++[6,6,2,2,2]) (R++[6,12,8,4,4])) : False := by
  have hn : Q≠[] := phase0_source_prefix_ne_nil Q R h0
  have he := List.dropLast_concat_getLast hn
  have hs : Q=Q.dropLast++[Q.getLastD 0] := by
    simpa only [List.getLastD_eq_getLast?,List.getLast?_eq_getLast hn,
      Option.getD_some] using he.symm
  rw [hs] at h227 h0
  have hi := phase227_fourth_tail P Q.dropLast (Q.getLastD 0) (by
    simpa only [List.append_assoc,List.singleton_append] using h227)
  have hz := phase0_fourth_zero Q.dropLast R (Q.getLastD 0) (by
    simpa only [List.append_assoc,List.singleton_append] using h0)
  rcases hi.2 with hi | hi <;> omega

/-- The actual228 interface retains the true227→0 closing edge and the
following0→1 edge. All other rows and all three prefixes remain arbitrary. -/
theorem returning_left_triple_trace_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P227 P0 P1 : List Nat)
    (hs227 : Q 227=P227++[10,12,12])
    (hs0 : Q 0=P0++[6,6,2])
    (hs1 : Q 1=P1++[6,12,8]) : False := by
  have h227 := h 227 (by decide)
  have h0 := h 0 (by decide)
  change Accept (leftFrame (tableFrame 75) 1 1 2)
    (Q 227++[10,10]) (Q 0++[2,2]) at h227
  change Accept (leftFrame (tableFrame 0) 0 2 4)
    (Q 0++[2,2]) (Q 1++[4,4]) at h0
  rw [hs227,hs0] at h227
  rw [hs0,hs1] at h0
  apply phase227_0_triple_trace_rejected P227 P0 P1
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using h227
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using h0

#print axioms phase227_0_triple_trace_rejected
#print axioms returning_left_triple_trace_rejected
end UniformCapLeftTailDynamics
