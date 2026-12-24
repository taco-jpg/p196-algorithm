import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 11 0 = 0 := by decide
private theorem pair1 : countPair 11 1 = 0 := by decide
private theorem pair2 : countPair 11 2 = 0 := by decide
private theorem pair3 : countPair 11 3 = 0 := by decide
private theorem pair4 : countPair 11 4 = 0 := by decide
private theorem pair5 : countPair 11 5 = 0 := by decide
private theorem pair6 : countPair 11 6 = 0 := by decide
private theorem pair7 : countPair 11 7 = 0 := by decide
private theorem pair8 : countPair 11 8 = 1 := by decide
private theorem pair9 : countPair 11 9 = 16 := by decide
private theorem pair10 : countPair 11 10 = 19 := by decide
private theorem pair11 : countPair 11 11 = 0 := by decide
private theorem pair12 : countPair 11 12 = 19 := by decide
private theorem pair13 : countPair 11 13 = 3 := by decide
private theorem pair14 : countPair 11 14 = 17 := by decide
private theorem pair15 : countPair 11 15 = 5 := by decide
private theorem pair16 : countPair 11 16 = 15 := by decide
private theorem pair17 : countPair 11 17 = 6 := by decide
private theorem pair18 : countPair 11 18 = 8 := by decide
theorem row11 : countRow 11 = 109 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row11
end NeutralNineCap.TransparentFourthCountSplit
