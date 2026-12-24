import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part00
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[], some 2⟩,
  ⟨[], some 4⟩,
  ⟨[], some 6⟩,
  ⟨[], some 8⟩,
  ⟨[], some 10⟩,
  ⟨[], some 12⟩,
  ⟨[], some 14⟩,
  ⟨[], some 16⟩,
  ⟨[], some 18⟩,
  ⟨[1, 0], some 0⟩,
  ⟨[1, 0], some 4⟩,
  ⟨[1, 0], some 10⟩,
  ⟨[1, 0], some 14⟩,
  ⟨[1, 0], some 16⟩,
  ⟨[1, 0], some 18⟩,
  ⟨[1, 0], none⟩,
  ⟨[1, 0, 10], some 0⟩,
  ⟨[1, 0, 10], some 10⟩,
  ⟨[1, 0, 10], none⟩,
  ⟨[1, 0, 11], some 14⟩,
  ⟨[1, 0, 13], none⟩,
  ⟨[1, 0, 14], some 14⟩,
  ⟨[1, 0, 14], some 16⟩,
  ⟨[1, 0, 14], none⟩,
  ⟨[1, 0, 15], some 16⟩,
  ⟨[1, 0, 3], some 10⟩,
  ⟨[1, 0, 7], some 0⟩,
  ⟨[1, 1], some 0⟩,
  ⟨[1, 1], some 10⟩,
  ⟨[1, 1], some 14⟩,
  ⟨[1, 1], some 16⟩,
  ⟨[1, 1], some 18⟩,
  ⟨[1, 1], none⟩,
  ⟨[1, 1, 10], none⟩,
  ⟨[1, 1, 11], some 14⟩,
  ⟨[1, 1, 13], none⟩,
  ⟨[1, 1, 14], some 14⟩,
  ⟨[1, 1, 3], some 10⟩,
  ⟨[1, 1, 7], some 18⟩,
  ⟨[1, 10], some 0⟩,
  ⟨[1, 10], some 4⟩,
  ⟨[1, 10], some 6⟩,
  ⟨[1, 10], some 8⟩,
  ⟨[1, 10], some 10⟩,
  ⟨[1, 10], some 12⟩,
  ⟨[1, 10], some 14⟩,
  ⟨[1, 10], some 16⟩,
  ⟨[1, 10], some 18⟩,
  ⟨[1, 10], none⟩,
  ⟨[1, 10, 10], some 0⟩,
  ⟨[1, 10, 10], some 10⟩,
  ⟨[1, 10, 10], some 14⟩,
  ⟨[1, 10, 10], none⟩,
  ⟨[1, 10, 11], some 14⟩,
  ⟨[1, 10, 13], some 14⟩,
  ⟨[1, 10, 13], none⟩,
  ⟨[1, 10, 14], some 14⟩,
  ⟨[1, 10, 14], some 16⟩,
  ⟨[1, 10, 2], none⟩,
  ⟨[1, 10, 3], some 10⟩,
  ⟨[1, 10, 6, 14], some 14⟩,
  ⟨[1, 10, 7], some 0⟩,
  ⟨[1, 10, 7], some 18⟩,
  ⟨[1, 10, 7], none⟩
]

def indices : List Nat := [926, 927, 928, 929, 930, 931, 932, 933, 934, 3, 4, 5, 6, 7, 8, 9, 0, 1736, 1, 2432, 937, 2433, 2434, 1740, 2957, 1742, 2, 62, 63, 64, 65, 66, 67, 1743, 2436, 945, 2437, 1746, 5396, 16, 17, 2439, 18, 19, 20, 21, 22, 23, 24, 1749, 1750, 2440, 1752, 2441, 4101, 1755, 2443, 3359, 1758, 1759, 15, 3360, 4685, 3362]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part00
