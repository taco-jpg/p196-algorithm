import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part04
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[1, 5, 3], some 16⟩,
  ⟨[1, 5, 3], some 18⟩,
  ⟨[1, 5, 5], some 18⟩,
  ⟨[1, 5, 7], some 0⟩,
  ⟨[1, 5, 7], some 18⟩,
  ⟨[1, 5, 9], some 10⟩,
  ⟨[1, 5, 9], some 14⟩,
  ⟨[1, 6], some 0⟩,
  ⟨[1, 6], some 4⟩,
  ⟨[1, 6], some 10⟩,
  ⟨[1, 6], some 14⟩,
  ⟨[1, 6], some 16⟩,
  ⟨[1, 6], some 18⟩,
  ⟨[1, 6], none⟩,
  ⟨[1, 6, 10], none⟩,
  ⟨[1, 6, 11], some 14⟩,
  ⟨[1, 6, 13], none⟩,
  ⟨[1, 6, 14], some 14⟩,
  ⟨[1, 6, 3], some 10⟩,
  ⟨[1, 6, 3], some 14⟩,
  ⟨[1, 6, 3], some 16⟩,
  ⟨[1, 6, 3], some 18⟩,
  ⟨[1, 6, 7], some 18⟩,
  ⟨[1, 6, 7], none⟩,
  ⟨[1, 7], some 0⟩,
  ⟨[1, 7], some 2⟩,
  ⟨[1, 7], some 4⟩,
  ⟨[1, 7], some 6⟩,
  ⟨[1, 7], some 8⟩,
  ⟨[1, 7], some 10⟩,
  ⟨[1, 7], some 12⟩,
  ⟨[1, 7], some 14⟩,
  ⟨[1, 7], some 16⟩,
  ⟨[1, 7], some 18⟩,
  ⟨[1, 7], none⟩,
  ⟨[1, 7, 1], some 10⟩,
  ⟨[1, 7, 1], some 14⟩,
  ⟨[1, 7, 1], some 16⟩,
  ⟨[1, 7, 1], none⟩,
  ⟨[1, 7, 10], some 0⟩,
  ⟨[1, 7, 10], some 6⟩,
  ⟨[1, 7, 10], some 10⟩,
  ⟨[1, 7, 10], some 12⟩,
  ⟨[1, 7, 10], some 14⟩,
  ⟨[1, 7, 10], some 16⟩,
  ⟨[1, 7, 10], some 18⟩,
  ⟨[1, 7, 10], none⟩,
  ⟨[1, 7, 11], some 0⟩,
  ⟨[1, 7, 11], some 2⟩,
  ⟨[1, 7, 11], some 4⟩,
  ⟨[1, 7, 11], some 6⟩,
  ⟨[1, 7, 11], some 8⟩,
  ⟨[1, 7, 11], some 10⟩,
  ⟨[1, 7, 11], some 14⟩,
  ⟨[1, 7, 11], some 16⟩,
  ⟨[1, 7, 11], some 18⟩,
  ⟨[1, 7, 11], none⟩,
  ⟨[1, 7, 11, 2], none⟩,
  ⟨[1, 7, 11, 7], none⟩,
  ⟨[1, 7, 12], some 0⟩,
  ⟨[1, 7, 12], some 8⟩,
  ⟨[1, 7, 12], some 10⟩,
  ⟨[1, 7, 12], some 14⟩,
  ⟨[1, 7, 12], some 16⟩
]

def indices : List Nat := [3419, 3962, 4612, 111, 3422, 114, 3964, 127, 128, 129, 130, 131, 132, 133, 121, 2532, 123, 2533, 3424, 3425, 3426, 3029, 3427, 126, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 2539, 4275, 2541, 145, 3735, 5091, 5222, 4845, 3433, 4137, 3435, 134, 137, 3436, 138, 3740, 3438, 139, 140, 1109, 3741, 141, 135, 136, 3742, 3441, 3442, 3443, 5011]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part04
