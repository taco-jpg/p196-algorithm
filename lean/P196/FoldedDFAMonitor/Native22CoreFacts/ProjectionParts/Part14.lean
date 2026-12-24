import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part14
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[2, 2, 3], some 16⟩,
  ⟨[2, 2, 3], some 18⟩,
  ⟨[2, 2, 4], some 14⟩,
  ⟨[2, 2, 5], some 16⟩,
  ⟨[2, 2, 6], some 10⟩,
  ⟨[2, 2, 6], some 12⟩,
  ⟨[2, 2, 6], some 16⟩,
  ⟨[2, 2, 6], some 18⟩,
  ⟨[2, 2, 7], some 10⟩,
  ⟨[2, 2, 7], some 14⟩,
  ⟨[2, 2, 7], some 18⟩,
  ⟨[2, 2, 9], some 10⟩,
  ⟨[2, 2, 9], some 14⟩,
  ⟨[2, 2, 9], some 18⟩,
  ⟨[2, 3], some 0⟩,
  ⟨[2, 3], some 10⟩,
  ⟨[2, 3], some 14⟩,
  ⟨[2, 3], some 16⟩,
  ⟨[2, 3], some 18⟩,
  ⟨[2, 3], none⟩,
  ⟨[2, 3, 10], none⟩,
  ⟨[2, 3, 13], none⟩,
  ⟨[2, 3, 14], some 14⟩,
  ⟨[2, 3, 2], none⟩,
  ⟨[2, 3, 3], some 10⟩,
  ⟨[2, 3, 7], some 0⟩,
  ⟨[2, 4], none⟩,
  ⟨[2, 4, 13], some 0⟩,
  ⟨[2, 5, 10], none⟩,
  ⟨[2, 5, 14], some 14⟩,
  ⟨[2, 6], some 10⟩,
  ⟨[2, 6], some 14⟩,
  ⟨[2, 6], some 16⟩,
  ⟨[2, 6], some 18⟩,
  ⟨[2, 6, 10], some 0⟩,
  ⟨[2, 6, 10], some 10⟩,
  ⟨[2, 6, 10], none⟩,
  ⟨[2, 6, 11], some 14⟩,
  ⟨[2, 6, 13], none⟩,
  ⟨[2, 6, 14], some 14⟩,
  ⟨[2, 6, 15], some 16⟩,
  ⟨[2, 6, 3], some 10⟩,
  ⟨[2, 6, 9], some 10⟩,
  ⟨[2, 6, 9], some 16⟩,
  ⟨[2, 7], some 0⟩,
  ⟨[2, 7], some 10⟩,
  ⟨[2, 7], some 14⟩,
  ⟨[2, 7], some 16⟩,
  ⟨[2, 7], some 18⟩,
  ⟨[2, 7], none⟩,
  ⟨[2, 7, 1], some 18⟩,
  ⟨[2, 7, 10], some 4⟩,
  ⟨[2, 7, 10], none⟩,
  ⟨[2, 7, 14], some 14⟩,
  ⟨[2, 7, 2], some 16⟩,
  ⟨[2, 7, 7], some 18⟩,
  ⟨[2, 7, 9], some 14⟩,
  ⟨[2, 8, 10], none⟩,
  ⟨[2, 8, 9], some 14⟩,
  ⟨[2, 9], some 10⟩,
  ⟨[2, 9], some 14⟩,
  ⟨[2, 9], some 16⟩,
  ⟨[2, 9], some 18⟩,
  ⟨[2, 9, 10], some 10⟩
]

def indices : List Nat := [4308, 4640, 2110, 2713, 2714, 410, 2715, 5343, 4545, 411, 5361, 2117, 2118, 1413, 427, 428, 1414, 429, 430, 431, 419, 1415, 4547, 421, 1744, 423, 433, 1852, 2720, 2721, 439, 440, 441, 442, 2722, 2723, 436, 2724, 4018, 2726, 4509, 3552, 2728, 2729, 444, 445, 3183, 446, 447, 448, 4643, 3554, 443, 3555, 5415, 4441, 5285, 2737, 4318, 1436, 450, 451, 452, 2139]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part14
