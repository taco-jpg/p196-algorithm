import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part12
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[2, 10, 7], some 16⟩,
  ⟨[2, 10, 7], some 18⟩,
  ⟨[2, 10, 7], none⟩,
  ⟨[2, 10, 9], some 4⟩,
  ⟨[2, 11], some 14⟩,
  ⟨[2, 11, 10], none⟩,
  ⟨[2, 11, 13], none⟩,
  ⟨[2, 11, 7], none⟩,
  ⟨[2, 13], some 0⟩,
  ⟨[2, 13], some 10⟩,
  ⟨[2, 13], some 14⟩,
  ⟨[2, 13], some 16⟩,
  ⟨[2, 13], some 18⟩,
  ⟨[2, 13], none⟩,
  ⟨[2, 13, 10], none⟩,
  ⟨[2, 13, 11], some 14⟩,
  ⟨[2, 13, 13], none⟩,
  ⟨[2, 13, 2], none⟩,
  ⟨[2, 13, 3], some 10⟩,
  ⟨[2, 13, 7], some 0⟩,
  ⟨[2, 13, 7], none⟩,
  ⟨[2, 13, 9], some 14⟩,
  ⟨[2, 13, 9], some 16⟩,
  ⟨[2, 13, 9], some 18⟩,
  ⟨[2, 13, 9], none⟩,
  ⟨[2, 14], some 4⟩,
  ⟨[2, 14], some 8⟩,
  ⟨[2, 14], some 14⟩,
  ⟨[2, 14], some 16⟩,
  ⟨[2, 14], none⟩,
  ⟨[2, 14, 11], some 14⟩,
  ⟨[2, 14, 13], none⟩,
  ⟨[2, 14, 3], some 10⟩,
  ⟨[2, 14, 6], some 14⟩,
  ⟨[2, 14, 7], some 0⟩,
  ⟨[2, 14, 7], some 10⟩,
  ⟨[2, 14, 7], some 14⟩,
  ⟨[2, 14, 7], some 16⟩,
  ⟨[2, 14, 7], none⟩,
  ⟨[2, 14, 9], some 0⟩,
  ⟨[2, 15], some 0⟩,
  ⟨[2, 15], some 2⟩,
  ⟨[2, 15], some 4⟩,
  ⟨[2, 15], some 6⟩,
  ⟨[2, 15], some 8⟩,
  ⟨[2, 15], some 10⟩,
  ⟨[2, 15], some 12⟩,
  ⟨[2, 15], some 14⟩,
  ⟨[2, 15], some 16⟩,
  ⟨[2, 15], some 18⟩,
  ⟨[2, 15], none⟩,
  ⟨[2, 15, 1], some 0⟩,
  ⟨[2, 15, 1], some 10⟩,
  ⟨[2, 15, 1], some 14⟩,
  ⟨[2, 15, 1], some 16⟩,
  ⟨[2, 15, 1], some 18⟩,
  ⟨[2, 15, 1], none⟩,
  ⟨[2, 15, 11], some 16⟩,
  ⟨[2, 15, 16], some 14⟩,
  ⟨[2, 15, 16], some 16⟩,
  ⟨[2, 15, 16], none⟩,
  ⟨[2, 15, 2], some 0⟩,
  ⟨[2, 15, 2], some 10⟩,
  ⟨[2, 15, 2], some 14⟩
]

def indices : List Nat := [3731, 3136, 2058, 3520, 375, 1343, 1344, 1873, 377, 1345, 1346, 378, 3998, 379, 1347, 3791, 2061, 2062, 1883, 3139, 376, 3140, 2673, 3141, 1188, 380, 3523, 381, 5477, 382, 4634, 2069, 2070, 4428, 3067, 4973, 3528, 3466, 2681, 1931, 397, 398, 399, 1363, 400, 1364, 401, 402, 403, 404, 405, 3148, 3036, 3969, 3149, 3038, 383, 3150, 3151, 3152, 1370, 2687, 384, 3437]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part12
