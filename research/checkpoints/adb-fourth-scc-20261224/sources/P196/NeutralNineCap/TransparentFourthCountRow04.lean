import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 4 0 = 0 := by decide
private theorem pair1 : countPair 4 1 = 0 := by decide
private theorem pair2 : countPair 4 2 = 0 := by decide
private theorem pair3 : countPair 4 3 = 0 := by decide
private theorem pair4 : countPair 4 4 = 0 := by decide
private theorem pair5 : countPair 4 5 = 0 := by decide
private theorem pair6 : countPair 4 6 = 0 := by decide
private theorem pair7 : countPair 4 7 = 0 := by decide
private theorem pair8 : countPair 4 8 = 0 := by decide
private theorem pair9 : countPair 4 9 = 8 := by decide
private theorem pair10 : countPair 4 10 = 0 := by decide
private theorem pair11 : countPair 4 11 = 0 := by decide
private theorem pair12 : countPair 4 12 = 0 := by decide
private theorem pair13 : countPair 4 13 = 0 := by decide
private theorem pair14 : countPair 4 14 = 0 := by decide
private theorem pair15 : countPair 4 15 = 0 := by decide
private theorem pair16 : countPair 4 16 = 0 := by decide
private theorem pair17 : countPair 4 17 = 0 := by decide
private theorem pair18 : countPair 4 18 = 0 := by decide
theorem row4 : countRow 4 = 8 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row4
end NeutralNineCap.TransparentFourthCountSplit
