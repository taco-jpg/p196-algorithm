import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 2 0 = 0 := by decide
private theorem pair1 : countPair 2 1 = 0 := by decide
private theorem pair2 : countPair 2 2 = 0 := by decide
private theorem pair3 : countPair 2 3 = 0 := by decide
private theorem pair4 : countPair 2 4 = 0 := by decide
private theorem pair5 : countPair 2 5 = 0 := by decide
private theorem pair6 : countPair 2 6 = 0 := by decide
private theorem pair7 : countPair 2 7 = 0 := by decide
private theorem pair8 : countPair 2 8 = 0 := by decide
private theorem pair9 : countPair 2 9 = 0 := by decide
private theorem pair10 : countPair 2 10 = 0 := by decide
private theorem pair11 : countPair 2 11 = 0 := by decide
private theorem pair12 : countPair 2 12 = 0 := by decide
private theorem pair13 : countPair 2 13 = 0 := by decide
private theorem pair14 : countPair 2 14 = 0 := by decide
private theorem pair15 : countPair 2 15 = 0 := by decide
private theorem pair16 : countPair 2 16 = 0 := by decide
private theorem pair17 : countPair 2 17 = 0 := by decide
private theorem pair18 : countPair 2 18 = 0 := by decide
theorem row2 : countRow 2 = 0 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row2
end NeutralNineCap.TransparentFourthCountSplit
