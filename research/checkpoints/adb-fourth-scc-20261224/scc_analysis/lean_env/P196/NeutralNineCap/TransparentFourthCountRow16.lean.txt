import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 16 0 = 14 := by decide
private theorem pair1 : countPair 16 1 = 9 := by decide
private theorem pair2 : countPair 16 2 = 12 := by decide
private theorem pair3 : countPair 16 3 = 11 := by decide
private theorem pair4 : countPair 16 4 = 10 := by decide
private theorem pair5 : countPair 16 5 = 13 := by decide
private theorem pair6 : countPair 16 6 = 9 := by decide
private theorem pair7 : countPair 16 7 = 15 := by decide
private theorem pair8 : countPair 16 8 = 5 := by decide
private theorem pair9 : countPair 16 9 = 17 := by decide
private theorem pair10 : countPair 16 10 = 5 := by decide
private theorem pair11 : countPair 16 11 = 19 := by decide
private theorem pair12 : countPair 16 12 = 1 := by decide
private theorem pair13 : countPair 16 13 = 19 := by decide
private theorem pair14 : countPair 16 14 = 1 := by decide
private theorem pair15 : countPair 16 15 = 1 := by decide
private theorem pair16 : countPair 16 16 = 0 := by decide
private theorem pair17 : countPair 16 17 = 0 := by decide
private theorem pair18 : countPair 16 18 = 0 := by decide
theorem row16 : countRow 16 = 161 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row16
end NeutralNineCap.TransparentFourthCountSplit
