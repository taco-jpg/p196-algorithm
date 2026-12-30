import P196.Dynamics.RepunitQuotients.Predecessors.Inverse

/-! Kernel-checked finite inverse layers, after the symbolic completeness bridge. -/

namespace PaperX07Predecessors

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem previous_doubling_false : previous doubling false = [doublingPredecessor] := by
  decide +kernel

theorem previous_doubling_true : previous doubling true = [] := by
  decide +kernel

theorem previous_doubling_predecessor_false : previous doublingPredecessor false = [] := by
  decide +kernel

theorem previous_doubling_predecessor_true : previous doublingPredecessor true = [] := by
  decide +kernel

private def checked0 : List Prefix := [⟨5, 0, -5, 0⟩, ⟨5, 0, 0, -5⟩, ⟨5, 0, 0, 0⟩]

theorem checked_layer_0 : layers 0 = checked0 := by
  rfl

private def checked1 : List Prefix := [⟨-2, -5, 3, -5⟩, ⟨-2, -5, 3, 0⟩, ⟨-2, -5, 0, 3⟩, ⟨-2, -5, 5, 2⟩, ⟨-2, -5, 0, 0⟩, ⟨-2, -5, 0, 5⟩, ⟨-2, -5, 5, 5⟩]

theorem checked_layer_1 : layers 1 = checked1 := by
  change previousLayer (layers 0) = checked1
  rw [checked_layer_0]
  decide +kernel

private def checked2 : List Prefix := [⟨-6, 3, -4, 3⟩, ⟨-6, 3, -4, 0⟩, ⟨-6, 3, -4, 5⟩, ⟨-6, 3, -5, -3⟩, ⟨-6, 3, 0, -4⟩, ⟨-6, 3, -3, 6⟩, ⟨-6, 3, -5, -5⟩, ⟨-6, 3, 0, -5⟩, ⟨-6, 3, 0, 0⟩, ⟨-6, 3, -5, -2⟩, ⟨-6, 3, 0, -3⟩, ⟨-6, 3, -3, 8⟩]

theorem checked_layer_2 : layers 2 = checked2 := by
  change previousLayer (layers 1) = checked2
  rw [checked_layer_1]
  decide +kernel

private def checked3 : List Prefix := [⟨-8, 7, -7, -3⟩, ⟨-8, 7, -7, -5⟩, ⟨-8, 7, -7, -2⟩, ⟨-8, 7, -8, 4⟩, ⟨-8, 7, -5, -7⟩, ⟨-8, 7, 0, -7⟩, ⟨3, 9, -9, -4⟩, ⟨3, 9, -9, 5⟩, ⟨3, 9, 0, 5⟩, ⟨-8, 7, -7, 8⟩, ⟨-8, 7, -8, 3⟩, ⟨-8, 7, 0, -8⟩, ⟨3, 9, -9, -5⟩, ⟨3, 9, -9, 4⟩, ⟨3, 9, 0, 4⟩, ⟨-8, 7, -5, -5⟩, ⟨-8, 7, 0, -5⟩, ⟨-8, 7, 0, 0⟩, ⟨3, 9, -9, 0⟩, ⟨3, 9, -9, 9⟩, ⟨3, 9, 0, 9⟩, ⟨-8, 7, -5, -6⟩, ⟨3, 9, -9, -3⟩, ⟨3, 9, -9, 6⟩, ⟨3, 9, 0, 6⟩, ⟨-8, 7, -7, 9⟩]

theorem checked_layer_3 : layers 3 = checked3 := by
  change previousLayer (layers 2) = checked3
  rw [checked_layer_2]
  decide +kernel

private def checked4 : List Prefix := [⟨-3, 0, -9, -7⟩, ⟨-3, 0, -9, -2⟩, ⟨-3, 0, -5, 8⟩, ⟨-3, 0, -9, -3⟩, ⟨-3, 0, -5, 7⟩, ⟨-3, 0, -9, -5⟩, ⟨-3, 0, -9, 0⟩, ⟨-3, 0, -9, -6⟩]

theorem checked_layer_4 : layers 4 = checked4 := by
  change previousLayer (layers 3) = checked4
  rw [checked_layer_3]
  decide +kernel

private def checked5 : List Prefix := [⟨-6, -5, 1, -9⟩, ⟨-6, -5, 1, -6⟩, ⟨-6, -5, 3, -1⟩, ⟨-6, -5, 1, -7⟩, ⟨-6, -5, 3, -2⟩, ⟨-6, -5, 1, -8⟩, ⟨-6, -5, 1, -5⟩, ⟨-6, -5, 1, 0⟩]

theorem checked_layer_5 : layers 5 = checked5 := by
  change previousLayer (layers 4) = checked5
  rw [checked_layer_4]
  decide +kernel

private def checked6 : List Prefix := [⟨-8, 3, -5, 1⟩, ⟨-8, 3, -5, 2⟩, ⟨-8, 3, -4, 5⟩, ⟨-8, 3, -4, 4⟩, ⟨-8, 3, -5, 3⟩, ⟨-8, 3, -5, 0⟩, ⟨-8, 3, -5, 5⟩, ⟨3, -8, 0, -9⟩, ⟨3, -8, 9, -9⟩, ⟨3, -8, 9, 0⟩, ⟨3, 1, 9, -9⟩, ⟨3, 1, 9, 0⟩]

theorem checked_layer_6 : layers 6 = checked6 := by
  change previousLayer (layers 5) = checked6
  rw [checked_layer_5]
  decide +kernel

private def checked7 : List Prefix := [⟨-3, -9, 0, 1⟩, ⟨-3, -9, 5, 0⟩, ⟨-3, -4, 0, -9⟩, ⟨-3, -4, 0, -5⟩]

theorem checked_layer_7 : layers 7 = checked7 := by
  change previousLayer (layers 6) = checked7
  rw [checked_layer_6]
  decide +kernel

private def checked8 : List Prefix := [⟨-6, -9, -5, 6⟩, ⟨-6, -9, -2, -5⟩, ⟨-6, -7, 0, 1⟩, ⟨-6, -7, 5, 0⟩, ⟨-6, -7, 0, 3⟩, ⟨-6, -7, 5, 2⟩]

theorem checked_layer_8 : layers 8 = checked8 := by
  change previousLayer (layers 7) = checked8
  rw [checked_layer_7]
  decide +kernel

private def checked9 : List Prefix := [⟨-8, 1, -8, 8⟩, ⟨-8, 1, -6, -7⟩, ⟨-8, 2, -5, -4⟩, ⟨-8, 2, 0, -5⟩, ⟨3, 0, 0, -9⟩, ⟨-8, 2, -3, 0⟩, ⟨-8, 2, -3, 5⟩, ⟨3, 0, -5, -4⟩, ⟨3, 0, -5, 5⟩, ⟨-8, 2, -5, -3⟩, ⟨-8, 2, 0, -4⟩, ⟨3, 0, 0, -7⟩, ⟨-8, 2, -3, 6⟩, ⟨3, 0, -5, -2⟩, ⟨3, 0, -5, 7⟩]

theorem checked_layer_9 : layers 9 = checked9 := by
  change previousLayer (layers 8) = checked9
  rw [checked_layer_8]
  decide +kernel

private def checked10 : List Prefix := [⟨-3, -5, 0, 1⟩, ⟨-3, -5, 5, 0⟩, ⟨-3, -5, 3, -7⟩, ⟨-3, -5, 3, -3⟩, ⟨-3, -5, 0, 2⟩, ⟨-3, -5, 5, 1⟩, ⟨-3, -5, 3, -6⟩, ⟨-3, -5, 3, -2⟩]

theorem checked_layer_10 : layers 10 = checked10 := by
  change previousLayer (layers 9) = checked10
  rw [checked_layer_9]
  decide +kernel

private def checked11 : List Prefix := [⟨-6, -7, -5, 6⟩, ⟨-6, -7, -2, -5⟩, ⟨-6, -7, -3, -8⟩, ⟨-6, -7, -3, -6⟩, ⟨-6, -7, -2, -4⟩]

theorem checked_layer_11 : layers 11 = checked11 := by
  change previousLayer (layers 10) = checked11
  rw [checked_layer_10]
  decide +kernel

private def checked12 : List Prefix := [⟨-8, 2, -8, 8⟩, ⟨-8, 2, -6, -7⟩, ⟨-8, 2, -7, 1⟩, ⟨-8, 2, -7, 2⟩]

theorem checked_layer_12 : layers 12 = checked12 := by
  change previousLayer (layers 11) = checked12
  rw [checked_layer_11]
  decide +kernel

private def checked13 : List Prefix := []

theorem checked_layer_13 : layers 13 = checked13 := by
  change previousLayer (layers 12) = checked13
  rw [checked_layer_12]
  decide +kernel

theorem layers_thirteen_empty : layers 13 = [] := checked_layer_13

theorem exact_layer_sizes : (List.range 14).map (fun n => (layers n).length) =
    [3,7,12,26,8,8,12,4,6,15,8,5,4,0] := by
  change [(layers 0).length, (layers 1).length, (layers 2).length, (layers 3).length, (layers 4).length, (layers 5).length, (layers 6).length, (layers 7).length, (layers 8).length, (layers 9).length, (layers 10).length, (layers 11).length, (layers 12).length, (layers 13).length] = _
  rw [checked_layer_0, checked_layer_1, checked_layer_2, checked_layer_3, checked_layer_4, checked_layer_5, checked_layer_6, checked_layer_7, checked_layer_8, checked_layer_9, checked_layer_10, checked_layer_11, checked_layer_12, checked_layer_13]
  rfl

end PaperX07Predecessors
