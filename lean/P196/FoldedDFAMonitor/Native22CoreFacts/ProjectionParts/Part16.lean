import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part16
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[4, 0, 14], some 14⟩,
  ⟨[4, 0, 3], some 10⟩,
  ⟨[4, 0, 7], some 18⟩,
  ⟨[4, 1], some 10⟩,
  ⟨[4, 1], some 14⟩,
  ⟨[4, 1], some 16⟩,
  ⟨[4, 1], some 18⟩,
  ⟨[4, 1], none⟩,
  ⟨[4, 1, 10], none⟩,
  ⟨[4, 1, 13], none⟩,
  ⟨[4, 1, 3], some 10⟩,
  ⟨[4, 1, 3], some 16⟩,
  ⟨[4, 1, 3], some 18⟩,
  ⟨[4, 1, 7], some 18⟩,
  ⟨[4, 1, 9], some 10⟩,
  ⟨[4, 10], some 0⟩,
  ⟨[4, 10], some 10⟩,
  ⟨[4, 10], some 14⟩,
  ⟨[4, 10], some 16⟩,
  ⟨[4, 10], some 18⟩,
  ⟨[4, 10], none⟩,
  ⟨[4, 10, 11], some 14⟩,
  ⟨[4, 10, 13], none⟩,
  ⟨[4, 10, 2], none⟩,
  ⟨[4, 10, 3], some 10⟩,
  ⟨[4, 10, 7], some 0⟩,
  ⟨[4, 10, 7], some 18⟩,
  ⟨[4, 10, 9], some 14⟩,
  ⟨[4, 11], some 0⟩,
  ⟨[4, 11], some 2⟩,
  ⟨[4, 11], some 4⟩,
  ⟨[4, 11], some 8⟩,
  ⟨[4, 11], some 10⟩,
  ⟨[4, 11], some 12⟩,
  ⟨[4, 11], some 16⟩,
  ⟨[4, 11], some 18⟩,
  ⟨[4, 11], none⟩,
  ⟨[4, 11, 0], some 0⟩,
  ⟨[4, 11, 0], some 10⟩,
  ⟨[4, 11, 0], some 14⟩,
  ⟨[4, 11, 0], some 16⟩,
  ⟨[4, 11, 0], some 18⟩,
  ⟨[4, 11, 0], none⟩,
  ⟨[4, 11, 10], some 12⟩,
  ⟨[4, 11, 10], none⟩,
  ⟨[4, 11, 11], some 0⟩,
  ⟨[4, 11, 11], some 10⟩,
  ⟨[4, 11, 11], some 14⟩,
  ⟨[4, 11, 11], some 16⟩,
  ⟨[4, 11, 11], some 18⟩,
  ⟨[4, 11, 11], none⟩,
  ⟨[4, 11, 13], some 0⟩,
  ⟨[4, 11, 13], some 4⟩,
  ⟨[4, 11, 13], some 10⟩,
  ⟨[4, 11, 13], some 12⟩,
  ⟨[4, 11, 13], some 16⟩,
  ⟨[4, 11, 13], some 18⟩,
  ⟨[4, 11, 13], none⟩,
  ⟨[4, 11, 14], some 0⟩,
  ⟨[4, 11, 14], some 10⟩,
  ⟨[4, 11, 14], some 14⟩,
  ⟨[4, 11, 14], some 18⟩,
  ⟨[4, 11, 14], none⟩,
  ⟨[4, 11, 2], some 0⟩
]

def indices : List Nat := [3826, 2163, 3205, 538, 539, 540, 541, 542, 2165, 2166, 2042, 3827, 3828, 4186, 2043, 500, 501, 4981, 502, 503, 504, 3831, 2172, 2173, 2174, 5547, 4188, 3833, 515, 516, 517, 518, 519, 520, 521, 522, 523, 2177, 2178, 2179, 3834, 4555, 2182, 2183, 505, 2184, 2185, 3836, 4448, 3838, 2006, 2189, 5141, 2191, 506, 3840, 3841, 507, 2194, 5028, 508, 4451, 4419, 2197]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part16
