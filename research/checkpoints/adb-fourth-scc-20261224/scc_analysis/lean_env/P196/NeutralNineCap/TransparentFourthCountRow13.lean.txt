import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 13 0 = 0 := by decide
private theorem pair1 : countPair 13 1 = 0 := by decide
private theorem pair2 : countPair 13 2 = 0 := by decide
private theorem pair3 : countPair 13 3 = 0 := by decide
private theorem pair4 : countPair 13 4 = 0 := by decide
private theorem pair5 : countPair 13 5 = 0 := by decide
private theorem pair6 : countPair 13 6 = 0 := by decide
private theorem pair7 : countPair 13 7 = 0 := by decide
private theorem pair8 : countPair 13 8 = 0 := by decide
private theorem pair9 : countPair 13 9 = 0 := by decide
private theorem pair10 : countPair 13 10 = 0 := by decide
private theorem pair11 : countPair 13 11 = 0 := by decide
private theorem pair12 : countPair 13 12 = 0 := by decide
private theorem pair13 : countPair 13 13 = 0 := by decide
private theorem pair14 : countPair 13 14 = 11 := by decide
private theorem pair15 : countPair 13 15 = 5 := by decide
private theorem pair16 : countPair 13 16 = 0 := by decide
private theorem pair17 : countPair 13 17 = 6 := by decide
private theorem pair18 : countPair 13 18 = 1 := by decide
theorem row13 : countRow 13 = 23 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row13
end NeutralNineCap.TransparentFourthCountSplit
