import P196.Dynamics.RepunitQuotients.Predecessors.ShortTest

namespace PaperX07Predecessors

def shortRow (a : Int) : List Prefix :=
  (choices.flatMap fun b => choices.map fun c => (⟨5, a, b, c⟩ : Prefix)).filter shortPossible

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_neg9 : shortRow (-9) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_neg8 : shortRow (-8) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_neg7 : shortRow (-7) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_neg6 : shortRow (-6) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_neg5 : shortRow (-5) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_neg4 : shortRow (-4) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_neg3 : shortRow (-3) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_neg2 : shortRow (-2) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_neg1 : shortRow (-1) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_0 : shortRow (0) = shortCandidates := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_1 : shortRow (1) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_2 : shortRow (2) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_3 : shortRow (3) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_4 : shortRow (4) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_5 : shortRow (5) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_6 : shortRow (6) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_7 : shortRow (7) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_8 : shortRow (8) = [] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem short_row_9 : shortRow (9) = [] := by decide +kernel

end PaperX07Predecessors
