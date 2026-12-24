import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part02
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[1, 15, 10], some 16⟩,
  ⟨[1, 15, 10], none⟩,
  ⟨[1, 15, 11], some 14⟩,
  ⟨[1, 15, 11], none⟩,
  ⟨[1, 15, 14], some 14⟩,
  ⟨[1, 15, 14], some 16⟩,
  ⟨[1, 15, 14], none⟩,
  ⟨[1, 15, 15], some 16⟩,
  ⟨[1, 15, 16], some 0⟩,
  ⟨[1, 15, 2], some 14⟩,
  ⟨[1, 15, 2], none⟩,
  ⟨[1, 15, 3], some 6⟩,
  ⟨[1, 15, 3], some 8⟩,
  ⟨[1, 15, 3], some 10⟩,
  ⟨[1, 15, 5], some 18⟩,
  ⟨[1, 15, 7], some 0⟩,
  ⟨[1, 15, 7], some 14⟩,
  ⟨[1, 15, 7], some 16⟩,
  ⟨[1, 15, 9], some 14⟩,
  ⟨[1, 15, 9], none⟩,
  ⟨[1, 16], some 0⟩,
  ⟨[1, 16], some 10⟩,
  ⟨[1, 16], some 14⟩,
  ⟨[1, 16], some 16⟩,
  ⟨[1, 16], some 18⟩,
  ⟨[1, 16], none⟩,
  ⟨[1, 16, 10], none⟩,
  ⟨[1, 16, 11], some 14⟩,
  ⟨[1, 16, 13], none⟩,
  ⟨[1, 16, 14], some 14⟩,
  ⟨[1, 16, 2], none⟩,
  ⟨[1, 16, 3], some 10⟩,
  ⟨[1, 16, 7], some 0⟩,
  ⟨[1, 16, 7], some 18⟩,
  ⟨[1, 16, 7], none⟩,
  ⟨[1, 17], some 0⟩,
  ⟨[1, 17], some 10⟩,
  ⟨[1, 17], some 14⟩,
  ⟨[1, 17], some 16⟩,
  ⟨[1, 17], some 18⟩,
  ⟨[1, 17], none⟩,
  ⟨[1, 17, 11], some 14⟩,
  ⟨[1, 17, 13], none⟩,
  ⟨[1, 17, 14], some 14⟩,
  ⟨[1, 17, 2], none⟩,
  ⟨[1, 17, 3], some 10⟩,
  ⟨[1, 17, 7], some 0⟩,
  ⟨[1, 17, 7], some 18⟩,
  ⟨[1, 2], some 0⟩,
  ⟨[1, 2], some 4⟩,
  ⟨[1, 2], some 10⟩,
  ⟨[1, 2], some 12⟩,
  ⟨[1, 2], some 14⟩,
  ⟨[1, 2], some 16⟩,
  ⟨[1, 2], some 18⟩,
  ⟨[1, 2], none⟩,
  ⟨[1, 2, 0], some 10⟩,
  ⟨[1, 2, 0], some 14⟩,
  ⟨[1, 2, 0], some 16⟩,
  ⟨[1, 2, 1], some 10⟩,
  ⟨[1, 2, 1], some 14⟩,
  ⟨[1, 2, 1], some 16⟩,
  ⟨[1, 2, 10], none⟩,
  ⟨[1, 2, 11], some 14⟩
]

def indices : List Nat := [2466, 2467, 3703, 2469, 2470, 3938, 1803, 4498, 2473, 4111, 3382, 3383, 3941, 3385, 4257, 3387, 5046, 5085, 2483, 2484, 51, 52, 53, 54, 55, 56, 2485, 3390, 4692, 2488, 4261, 3393, 3394, 3395, 4117, 1826, 57, 58, 59, 60, 61, 3397, 4952, 3399, 4953, 4120, 5048, 3403, 75, 77, 78, 79, 80, 81, 82, 83, 1834, 1835, 2501, 1837, 1838, 2502, 1840, 5555]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part02
