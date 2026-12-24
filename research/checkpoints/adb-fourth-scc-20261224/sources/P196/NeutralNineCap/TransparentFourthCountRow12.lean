import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 12 0 = 10 := by decide
private theorem pair1 : countPair 12 1 = 11 := by decide
private theorem pair2 : countPair 12 2 = 9 := by decide
private theorem pair3 : countPair 12 3 = 15 := by decide
private theorem pair4 : countPair 12 4 = 5 := by decide
private theorem pair5 : countPair 12 5 = 17 := by decide
private theorem pair6 : countPair 12 6 = 0 := by decide
private theorem pair7 : countPair 12 7 = 0 := by decide
private theorem pair8 : countPair 12 8 = 0 := by decide
private theorem pair9 : countPair 12 9 = 19 := by decide
private theorem pair10 : countPair 12 10 = 0 := by decide
private theorem pair11 : countPair 12 11 = 0 := by decide
private theorem pair12 : countPair 12 12 = 0 := by decide
private theorem pair13 : countPair 12 13 = 0 := by decide
private theorem pair14 : countPair 12 14 = 0 := by decide
private theorem pair15 : countPair 12 15 = 0 := by decide
private theorem pair16 : countPair 12 16 = 0 := by decide
private theorem pair17 : countPair 12 17 = 0 := by decide
private theorem pair18 : countPair 12 18 = 0 := by decide
theorem row12 : countRow 12 = 86 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row12
end NeutralNineCap.TransparentFourthCountSplit
