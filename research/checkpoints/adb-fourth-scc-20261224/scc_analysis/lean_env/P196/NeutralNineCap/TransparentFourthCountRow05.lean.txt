import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 5 0 = 0 := by decide
private theorem pair1 : countPair 5 1 = 0 := by decide
private theorem pair2 : countPair 5 2 = 1 := by decide
private theorem pair3 : countPair 5 3 = 16 := by decide
private theorem pair4 : countPair 5 4 = 14 := by decide
private theorem pair5 : countPair 5 5 = 0 := by decide
private theorem pair6 : countPair 5 6 = 19 := by decide
private theorem pair7 : countPair 5 7 = 3 := by decide
private theorem pair8 : countPair 5 8 = 0 := by decide
private theorem pair9 : countPair 5 9 = 0 := by decide
private theorem pair10 : countPair 5 10 = 15 := by decide
private theorem pair11 : countPair 5 11 = 7 := by decide
private theorem pair12 : countPair 5 12 = 5 := by decide
private theorem pair13 : countPair 5 13 = 0 := by decide
private theorem pair14 : countPair 5 14 = 11 := by decide
private theorem pair15 : countPair 5 15 = 10 := by decide
private theorem pair16 : countPair 5 16 = 9 := by decide
private theorem pair17 : countPair 5 17 = 0 := by decide
private theorem pair18 : countPair 5 18 = 7 := by decide
theorem row5 : countRow 5 = 117 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row5
end NeutralNineCap.TransparentFourthCountSplit
