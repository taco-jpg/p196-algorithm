import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 17 0 = 0 := by decide
private theorem pair1 : countPair 17 1 = 0 := by decide
private theorem pair2 : countPair 17 2 = 0 := by decide
private theorem pair3 : countPair 17 3 = 0 := by decide
private theorem pair4 : countPair 17 4 = 0 := by decide
private theorem pair5 : countPair 17 5 = 0 := by decide
private theorem pair6 : countPair 17 6 = 0 := by decide
private theorem pair7 : countPair 17 7 = 0 := by decide
private theorem pair8 : countPair 17 8 = 0 := by decide
private theorem pair9 : countPair 17 9 = 0 := by decide
private theorem pair10 : countPair 17 10 = 0 := by decide
private theorem pair11 : countPair 17 11 = 0 := by decide
private theorem pair12 : countPair 17 12 = 0 := by decide
private theorem pair13 : countPair 17 13 = 0 := by decide
private theorem pair14 : countPair 17 14 = 0 := by decide
private theorem pair15 : countPair 17 15 = 0 := by decide
private theorem pair16 : countPair 17 16 = 0 := by decide
private theorem pair17 : countPair 17 17 = 0 := by decide
private theorem pair18 : countPair 17 18 = 0 := by decide
theorem row17 : countRow 17 = 0 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row17
end NeutralNineCap.TransparentFourthCountSplit
