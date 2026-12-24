import P196.NeutralNineCap.TransparentFourthCountBase
namespace NeutralNineCap.TransparentFourthCountSplit
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
private theorem pair0 : countPair 0 0 = 0 := by decide
private theorem pair1 : countPair 0 1 = 0 := by decide
private theorem pair2 : countPair 0 2 = 0 := by decide
private theorem pair3 : countPair 0 3 = 0 := by decide
private theorem pair4 : countPair 0 4 = 0 := by decide
private theorem pair5 : countPair 0 5 = 0 := by decide
private theorem pair6 : countPair 0 6 = 0 := by decide
private theorem pair7 : countPair 0 7 = 0 := by decide
private theorem pair8 : countPair 0 8 = 0 := by decide
private theorem pair9 : countPair 0 9 = 0 := by decide
private theorem pair10 : countPair 0 10 = 0 := by decide
private theorem pair11 : countPair 0 11 = 0 := by decide
private theorem pair12 : countPair 0 12 = 0 := by decide
private theorem pair13 : countPair 0 13 = 0 := by decide
private theorem pair14 : countPair 0 14 = 0 := by decide
private theorem pair15 : countPair 0 15 = 0 := by decide
private theorem pair16 : countPair 0 16 = 0 := by decide
private theorem pair17 : countPair 0 17 = 0 := by decide
private theorem pair18 : countPair 0 18 = 0 := by decide
theorem row0 : countRow 0 = 0 := by
  unfold countRow
  rw [range19]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pair0, pair1, pair2, pair3, pair4, pair5, pair6, pair7, pair8, pair9, pair10, pair11, pair12, pair13, pair14, pair15, pair16, pair17, pair18] <;> decide
#print axioms row0
end NeutralNineCap.TransparentFourthCountSplit
