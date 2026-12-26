import P196.W20ScalarT240.Terminal53B13Fifths
import P196.W20ScalarT240.Terminal49OneBack

/-!
Thin same-row composition of the corrected B13 history and actual48-to49
four1 obstruction. All dependencies remain source-reviewed or pending;
this file claims no canonical acceptance or original196 capture.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal53B13Reduced
open JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Actual B13 source-five alternatives have only the earlier49 four6
branch, with fifth5 or7 and its actual fifth5 inlet0 condition. -/
theorem caps_phase52_b13_reduced
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h52 : (rows.getD (b+52) []).take 5∈
      [[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]]) :
    let Q := rows.getD (b+49) []
    Q.take 4=[10,8,6,6] ∧ (Q.getD 4 0=5 ∨ Q.getD 4 0=7) ∧
      (Q.getD 4 0=5 → highCarry (b+49) Q 5=0) := by
  let Q := rows.getD (b+49) []
  have hist := Terminal53B13Fifths.caps_phase52_b13_fifth_history
    width rows hc b hb h52
  change (Q.take 4=[10,8,6,1] ∧
      (Q.getD 4 0=10 ∨ Q.getD 4 0=12 ∨ Q.getD 4 0=13 ∨
       Q.getD 4 0=15 ∨ Q.getD 4 0=17) ∧
      (Q.getD 4 0=10 → highCarry (b+49) Q 5=1)) ∨
    (Q.take 4=[10,8,6,6] ∧
      (Q.getD 4 0=0 ∨ Q.getD 4 0=2 ∨ Q.getD 4 0=3 ∨
       Q.getD 4 0=5 ∨ Q.getD 4 0=7) ∧
      (Q.getD 4 0=5 → highCarry (b+49) Q 5=0)) at hist
  rcases hist with ⟨hfour,hfifth,hcarry⟩ | ⟨hfour,_,_⟩
  · have hlarge : 10≤Q.getD 4 0 := by omega
    exact False.elim
      (Terminal49OneBack.caps_phase49_four_one_large_fifth_impossible
        width rows hc b hb hfour hlarge hcarry)
  · have hrest := Terminal53B13Fifths.caps_phase52_b13_six_fifths
      width rows hc b hb h52 hfour
    exact ⟨hfour,hrest⟩

/-- The forward target lower12 remains explicit. This is a necessary
earlier-row restriction for actual third53=6, never a cap realization. -/
theorem caps_phase53_six_lower_reduced
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h6 : (rows.getD (b+53) []).getD 2 0=6)
    (h12 : 12≤(rows.getD (b+53) []).getD 3 0) :
    let Q := rows.getD (b+49) []
    Q.take 4=[10,8,6,6] ∧ (Q.getD 4 0=5 ∨ Q.getD 4 0=7) ∧
      (Q.getD 4 0=5 → highCarry (b+49) Q 5=0) := by
  exact caps_phase52_b13_reduced width rows hc b hb
    (Terminal53C13Boundary.caps_phase53_six_lower_B_predecessors
      width rows hc b hb h6 h12)

#print axioms caps_phase52_b13_reduced
#print axioms caps_phase53_six_lower_reduced
end W20ScalarT240.Terminal53B13Reduced
