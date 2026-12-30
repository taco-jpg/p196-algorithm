import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Witnesses0
import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Witnesses1
import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Witnesses2
import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Witnesses3
import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Witnesses4
import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Witnesses5
import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Witnesses6
import P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.Witnesses7

/-! Concrete arithmetic paths for the adjacent swap obstructions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def forcedPairs : List (Nat × Nat) :=
  [(0, 7), (0, 15), (1, 3), (1, 4), (1, 7), (1, 14), (2, 3), (2, 6), (2, 8), (2, 12), (2, 15), (3, 9), (3, 15), (4, 6), (4, 7), (4, 10), (4, 11), (4, 14), (4, 15), (4, 16), (5, 6), (5, 10), (6, 9), (6, 10), (6, 13), (6, 14), (6, 16), (7, 13), (7, 14), (7, 16), (7, 18), (8, 9), (8, 12), (9, 13), (9, 14), (10, 11), (10, 15), (11, 16), (11, 17), (11, 18), (12, 13), (14, 16), (16, 17)]

/-- Every listed pair fails to commute in every passing machine. -/
theorem all_required {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true)
    (edge : Nat × Nat) (member : edge ∈ forcedPairs) :
    ¬ Commutes B.toDFA edge.1 edge.2 := by
  simp only [forcedPairs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair00_07 B raw rb pass
  · exact pair00_15 B raw rb pass
  · exact pair01_03 B raw rb pass
  · exact pair01_04 B raw rb pass
  · exact pair01_07 B raw rb pass
  · exact pair01_14 B raw rb pass
  · exact pair02_03 B raw rb pass
  · exact pair02_06 B raw rb pass
  · exact pair02_08 B raw rb pass
  · exact pair02_12 B raw rb pass
  · exact pair02_15 B raw rb pass
  · exact pair03_09 B raw rb pass
  · exact pair03_15 B raw rb pass
  · exact pair04_06 B raw rb pass
  · exact pair04_07 B raw rb pass
  · exact pair04_10 B raw rb pass
  · exact pair04_11 B raw rb pass
  · exact pair04_14 B raw rb pass
  · exact pair04_15 B raw rb pass
  · exact pair04_16 B raw rb pass
  · exact pair05_06 B raw rb pass
  · exact pair05_10 B raw rb pass
  · exact pair06_09 B raw rb pass
  · exact pair06_10 B raw rb pass
  · exact pair06_13 B raw rb pass
  · exact pair06_14 B raw rb pass
  · exact pair06_16 B raw rb pass
  · exact pair07_13 B raw rb pass
  · exact pair07_14 B raw rb pass
  · exact pair07_16 B raw rb pass
  · exact pair07_18 B raw rb pass
  · exact pair08_09 B raw rb pass
  · exact pair08_12 B raw rb pass
  · exact pair09_13 B raw rb pass
  · exact pair09_14 B raw rb pass
  · exact pair10_11 B raw rb pass
  · exact pair10_15 B raw rb pass
  · exact pair11_16 B raw rb pass
  · exact pair11_17 B raw rb pass
  · exact pair11_18 B raw rb pass
  · exact pair12_13 B raw rb pass
  · exact pair14_16 B raw rb pass
  · exact pair16_17 B raw rb pass

#print axioms all_required
end Fusion196.AdjacentSwaps
