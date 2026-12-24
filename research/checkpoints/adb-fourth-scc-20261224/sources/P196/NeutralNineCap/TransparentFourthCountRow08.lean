import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 8 0 = 0 := by decide
private theorem pair1 : countPair 8 1 = 0 := by decide
private theorem pair2 : countPair 8 2 = 0 := by decide
private theorem pair3 : countPair 8 3 = 0 := by decide
private theorem pair4 : countPair 8 4 = 0 := by decide
private theorem pair5 : countPair 8 5 = 0 := by decide
private theorem pair6 : countPair 8 6 = 0 := by decide
private theorem pair7 : countPair 8 7 = 0 := by decide
private theorem pair8 : countPair 8 8 = 0 := by decide
private theorem pair9 : countPair 8 9 = 0 := by decide
private theorem pair10 : countPair 8 10 = 0 := by decide
private theorem pair11 : countPair 8 11 = 0 := by decide
private theorem pair12 : countPair 8 12 = 0 := by decide
private theorem pair13 : countPair 8 13 = 0 := by decide
private theorem pair14 : countPair 8 14 = 0 := by decide
private theorem pair15 : countPair 8 15 = 0 := by decide
private theorem pair16 : countPair 8 16 = 0 := by decide
private theorem pair17 : countPair 8 17 = 0 := by decide
private theorem pair18 : countPair 8 18 = 0 := by decide
theorem row8 : countRow 8 = 0 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row8
end NeutralNineCap.TransparentFourthCountSplit
