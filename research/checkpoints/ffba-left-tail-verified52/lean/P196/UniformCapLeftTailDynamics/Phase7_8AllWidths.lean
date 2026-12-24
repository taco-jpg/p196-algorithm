import P196.UniformCapLeftTailDynamics.Phase7WidthTwo
import P196.UniformCapLeftTailDynamics.Phase8Obstruction

/-! The exact phase-seven/eight suffix obstruction needs no extra width
assumption. Physical phase seven excludes the missing-third-cell case. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 1000000

/-- Both accepted edges share the entire middle cap. The displayed
two-cell suffixes alone suffice; no third coefficient is assumed. -/
theorem phase7_8_penultimate_all_widths (P Q R : List Nat) (z x : Nat)
    (h7 : Accept (leftFrame (tableFrame 7) 0 4 8)
      (P++[2,4,4,4]) (Q++[8,8,8,8]))
    (h8 : Accept (leftFrame (tableFrame 8) 0 8 16)
      (Q++[8,8,8,8]) (R++[z,x,16,16])) :
    z=12+exitCarry P (tableFrame 7).lowIn ∧ (z=12 ∨ z=13) := by
  have hn : Q≠[] := phase7_target_prefix_ne_nil P Q h7
  have he := List.dropLast_concat_getLast hn
  have hs : Q=Q.dropLast++[Q.getLastD 0] := by
    simpa only [List.getLastD_eq_getLast?,List.getLast?_eq_getLast hn,
      Option.getD_some] using he.symm
  rw [hs] at h7 h8
  apply phase7_8_penultimate P Q.dropLast R (Q.getLastD 0) z x
  · simpa only [List.append_assoc,List.singleton_append] using h7
  · simpa only [List.append_assoc,List.singleton_append] using h8

theorem phase7_8_excludes_penultimate16_all_widths (P Q R : List Nat) (x : Nat)
    (h7 : Accept (leftFrame (tableFrame 7) 0 4 8)
      (P++[2,4,4,4]) (Q++[8,8,8,8]))
    (h8 : Accept (leftFrame (tableFrame 8) 0 8 16)
      (Q++[8,8,8,8]) (R++[16,x,16,16])) : False := by
  have hz := (phase7_8_penultimate_all_widths P Q R 16 x h7 h8).2
  omega

/-- The original returned-left-cap interface supplies the two actual
edges. Prefixes at phases seven, eight, and nine remain independently sized. -/
theorem returning_left_phase7_8_penultimate_all_widths
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P7 P8 P9 : List Nat) (z x : Nat)
    (hs7 : Q 7=P7++[2,4]) (hs8 : Q 8=P8++[8,8])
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
  apply phase7_8_penultimate_all_widths P7 P8 P9 z x
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using h7
  · simpa only [List.append_assoc,List.cons_append,List.nil_append] using h8

theorem returning_left_phase7_8_excludes_penultimate16_all_widths
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P7 P8 P9 : List Nat) (x : Nat)
    (hs7 : Q 7=P7++[2,4]) (hs8 : Q 8=P8++[8,8])
    (hs9 : Q 9=P9++[16,x]) : False := by
  have hz := (returning_left_phase7_8_penultimate_all_widths
    Q h P7 P8 P9 16 x hs7 hs8 hs9).2
  omega

#print axioms phase7_8_penultimate_all_widths
#print axioms phase7_8_excludes_penultimate16_all_widths
#print axioms returning_left_phase7_8_penultimate_all_widths
#print axioms returning_left_phase7_8_excludes_penultimate16_all_widths
end UniformCapLeftTailDynamics
