import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part05
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[1, 7, 12], none⟩,
  ⟨[1, 7, 13], some 0⟩,
  ⟨[1, 7, 13], some 4⟩,
  ⟨[1, 7, 13], some 10⟩,
  ⟨[1, 7, 13], some 14⟩,
  ⟨[1, 7, 13], some 16⟩,
  ⟨[1, 7, 13], some 18⟩,
  ⟨[1, 7, 13], none⟩,
  ⟨[1, 7, 14], some 0⟩,
  ⟨[1, 7, 14], some 10⟩,
  ⟨[1, 7, 14], some 14⟩,
  ⟨[1, 7, 14], some 16⟩,
  ⟨[1, 7, 14], some 18⟩,
  ⟨[1, 7, 14], none⟩,
  ⟨[1, 7, 15], some 0⟩,
  ⟨[1, 7, 15], some 10⟩,
  ⟨[1, 7, 15], some 14⟩,
  ⟨[1, 7, 15], some 16⟩,
  ⟨[1, 7, 15], some 18⟩,
  ⟨[1, 7, 2], some 10⟩,
  ⟨[1, 7, 2], some 14⟩,
  ⟨[1, 7, 2], some 18⟩,
  ⟨[1, 7, 2], none⟩,
  ⟨[1, 7, 3], some 10⟩,
  ⟨[1, 7, 3], some 16⟩,
  ⟨[1, 7, 3], some 18⟩,
  ⟨[1, 7, 3, 2], none⟩,
  ⟨[1, 7, 4], some 10⟩,
  ⟨[1, 7, 4], some 14⟩,
  ⟨[1, 7, 4], some 16⟩,
  ⟨[1, 7, 4], some 18⟩,
  ⟨[1, 7, 5], some 10⟩,
  ⟨[1, 7, 5], some 14⟩,
  ⟨[1, 7, 5], some 16⟩,
  ⟨[1, 7, 5], none⟩,
  ⟨[1, 7, 6], some 10⟩,
  ⟨[1, 7, 6], some 14⟩,
  ⟨[1, 7, 6], some 16⟩,
  ⟨[1, 7, 6], some 18⟩,
  ⟨[1, 7, 6], none⟩,
  ⟨[1, 7, 7], some 0⟩,
  ⟨[1, 7, 7], some 10⟩,
  ⟨[1, 7, 7], some 14⟩,
  ⟨[1, 7, 7], some 16⟩,
  ⟨[1, 7, 7], some 18⟩,
  ⟨[1, 7, 7], none⟩,
  ⟨[1, 7, 8], some 10⟩,
  ⟨[1, 7, 8], some 14⟩,
  ⟨[1, 7, 8], some 16⟩,
  ⟨[1, 7, 8], some 18⟩,
  ⟨[1, 7, 9], some 10⟩,
  ⟨[1, 7, 9], some 14⟩,
  ⟨[1, 7, 9], some 16⟩,
  ⟨[1, 7, 9], some 18⟩,
  ⟨[1, 7, 9], none⟩,
  ⟨[1, 8], some 0⟩,
  ⟨[1, 8], some 10⟩,
  ⟨[1, 8], some 14⟩,
  ⟨[1, 8], some 16⟩,
  ⟨[1, 8], some 18⟩,
  ⟨[1, 8], none⟩,
  ⟨[1, 8, 10], none⟩,
  ⟨[1, 8, 13], none⟩,
  ⟨[1, 8, 14], some 14⟩
]

def indices : List Nat := [3445, 3446, 3744, 3448, 3449, 4963, 5162, 3452, 3453, 3747, 3455, 142, 3456, 143, 3457, 3748, 3749, 3460, 144, 3750, 5298, 3752, 146, 3464, 3753, 3754, 147, 2580, 3467, 2582, 3755, 2584, 3974, 1937, 148, 2586, 4784, 2588, 4850, 149, 150, 5014, 3760, 3761, 3978, 151, 3476, 3763, 3478, 3479, 4524, 3481, 3482, 3765, 154, 167, 168, 169, 170, 171, 172, 4146, 3485, 166]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part05
