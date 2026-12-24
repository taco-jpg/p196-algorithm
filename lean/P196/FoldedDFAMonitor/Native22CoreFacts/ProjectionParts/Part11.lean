import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part11
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[18, 2], some 10⟩,
  ⟨[18, 2], some 12⟩,
  ⟨[18, 2], some 14⟩,
  ⟨[18, 2], some 16⟩,
  ⟨[18, 2], some 18⟩,
  ⟨[18, 2], none⟩,
  ⟨[18, 4], some 0⟩,
  ⟨[18, 4], some 10⟩,
  ⟨[18, 4], some 14⟩,
  ⟨[18, 4], some 16⟩,
  ⟨[18, 4], some 18⟩,
  ⟨[18, 4], none⟩,
  ⟨[18, 7], some 2⟩,
  ⟨[18, 7], some 8⟩,
  ⟨[18, 7], some 12⟩,
  ⟨[18, 7], some 14⟩,
  ⟨[18, 7], some 16⟩,
  ⟨[18, 7], none⟩,
  ⟨[18, 9], some 0⟩,
  ⟨[18, 9], some 6⟩,
  ⟨[18, 9], some 10⟩,
  ⟨[18, 9], some 12⟩,
  ⟨[18, 9], some 14⟩,
  ⟨[18, 9], some 16⟩,
  ⟨[18, 9], some 18⟩,
  ⟨[18, 9], none⟩,
  ⟨[18], some 0⟩,
  ⟨[18], some 2⟩,
  ⟨[18], some 4⟩,
  ⟨[18], some 6⟩,
  ⟨[18], some 8⟩,
  ⟨[18], some 10⟩,
  ⟨[18], some 12⟩,
  ⟨[18], some 14⟩,
  ⟨[18], some 16⟩,
  ⟨[18], some 18⟩,
  ⟨[18], none⟩,
  ⟨[2, 0], some 10⟩,
  ⟨[2, 0], none⟩,
  ⟨[2, 0, 10], none⟩,
  ⟨[2, 0, 11], some 14⟩,
  ⟨[2, 0, 14], some 14⟩,
  ⟨[2, 0, 9], some 10⟩,
  ⟨[2, 0, 9], some 16⟩,
  ⟨[2, 1], some 14⟩,
  ⟨[2, 1, 13], none⟩,
  ⟨[2, 1, 14], some 14⟩,
  ⟨[2, 10], some 4⟩,
  ⟨[2, 10], some 10⟩,
  ⟨[2, 10], some 14⟩,
  ⟨[2, 10], none⟩,
  ⟨[2, 10, 10], none⟩,
  ⟨[2, 10, 11], some 12⟩,
  ⟨[2, 10, 11], some 14⟩,
  ⟨[2, 10, 13], none⟩,
  ⟨[2, 10, 14], some 4⟩,
  ⟨[2, 10, 14], some 14⟩,
  ⟨[2, 10, 14], some 16⟩,
  ⟨[2, 10, 14], none⟩,
  ⟨[2, 10, 3], some 6⟩,
  ⟨[2, 10, 3], some 10⟩,
  ⟨[2, 10, 6], some 14⟩,
  ⟨[2, 10, 7], some 10⟩,
  ⟨[2, 10, 7], some 14⟩
]

def indices : List Nat := [3784, 3121, 3510, 1308, 2034, 333, 4719, 3512, 3125, 1313, 4632, 3126, 2039, 334, 4299, 335, 336, 337, 338, 3787, 1318, 1319, 1320, 339, 1321, 1322, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 362, 363, 1323, 2656, 2657, 2044, 2658, 407, 1328, 2659, 371, 372, 373, 374, 367, 2047, 3515, 368, 3516, 3131, 3132, 369, 3788, 2053, 3997, 2666, 3519]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part11
