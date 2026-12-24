import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 3 0 = 1 := by decide
private theorem pair1 : countPair 3 1 = 18 := by decide
private theorem pair2 : countPair 3 2 = 17 := by decide
private theorem pair3 : countPair 3 3 = 3 := by decide
private theorem pair4 : countPair 3 4 = 2 := by decide
private theorem pair5 : countPair 3 5 = 0 := by decide
private theorem pair6 : countPair 3 6 = 0 := by decide
private theorem pair7 : countPair 3 7 = 0 := by decide
private theorem pair8 : countPair 3 8 = 0 := by decide
private theorem pair9 : countPair 3 9 = 0 := by decide
private theorem pair10 : countPair 3 10 = 0 := by decide
private theorem pair11 : countPair 3 11 = 6 := by decide
private theorem pair12 : countPair 3 12 = 9 := by decide
private theorem pair13 : countPair 3 13 = 9 := by decide
private theorem pair14 : countPair 3 14 = 0 := by decide
private theorem pair15 : countPair 3 15 = 4 := by decide
private theorem pair16 : countPair 3 16 = 0 := by decide
private theorem pair17 : countPair 3 17 = 0 := by decide
private theorem pair18 : countPair 3 18 = 0 := by decide
theorem row3 : countRow 3 = 69 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row3
end NeutralNineCap.TransparentFourthCountSplit
