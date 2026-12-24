import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 14 0 = 12 := by decide
private theorem pair1 : countPair 14 1 = 7 := by decide
private theorem pair2 : countPair 14 2 = 10 := by decide
private theorem pair3 : countPair 14 3 = 10 := by decide
private theorem pair4 : countPair 14 4 = 6 := by decide
private theorem pair5 : countPair 14 5 = 0 := by decide
private theorem pair6 : countPair 14 6 = 7 := by decide
private theorem pair7 : countPair 14 7 = 15 := by decide
private theorem pair8 : countPair 14 8 = 0 := by decide
private theorem pair9 : countPair 14 9 = 9 := by decide
private theorem pair10 : countPair 14 10 = 3 := by decide
private theorem pair11 : countPair 14 11 = 19 := by decide
private theorem pair12 : countPair 14 12 = 8 := by decide
private theorem pair13 : countPair 14 13 = 1 := by decide
private theorem pair14 : countPair 14 14 = 0 := by decide
private theorem pair15 : countPair 14 15 = 0 := by decide
private theorem pair16 : countPair 14 16 = 0 := by decide
private theorem pair17 : countPair 14 17 = 0 := by decide
private theorem pair18 : countPair 14 18 = 0 := by decide
theorem row14 : countRow 14 = 107 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row14
end NeutralNineCap.TransparentFourthCountSplit
