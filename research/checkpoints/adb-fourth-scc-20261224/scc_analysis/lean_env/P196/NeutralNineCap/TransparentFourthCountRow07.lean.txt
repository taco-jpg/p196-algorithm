import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 7 0 = 0 := by decide
private theorem pair1 : countPair 7 1 = 0 := by decide
private theorem pair2 : countPair 7 2 = 0 := by decide
private theorem pair3 : countPair 7 3 = 0 := by decide
private theorem pair4 : countPair 7 4 = 1 := by decide
private theorem pair5 : countPair 7 5 = 18 := by decide
private theorem pair6 : countPair 7 6 = 19 := by decide
private theorem pair7 : countPair 7 7 = 3 := by decide
private theorem pair8 : countPair 7 8 = 17 := by decide
private theorem pair9 : countPair 7 9 = 5 := by decide
private theorem pair10 : countPair 7 10 = 17 := by decide
private theorem pair11 : countPair 7 11 = 7 := by decide
private theorem pair12 : countPair 7 12 = 13 := by decide
private theorem pair13 : countPair 7 13 = 9 := by decide
private theorem pair14 : countPair 7 14 = 13 := by decide
private theorem pair15 : countPair 7 15 = 10 := by decide
private theorem pair16 : countPair 7 16 = 9 := by decide
private theorem pair17 : countPair 7 17 = 12 := by decide
private theorem pair18 : countPair 7 18 = 9 := by decide
theorem row7 : countRow 7 = 162 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row7
end NeutralNineCap.TransparentFourthCountSplit
