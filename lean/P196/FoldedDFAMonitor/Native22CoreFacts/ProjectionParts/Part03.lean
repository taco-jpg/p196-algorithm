import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part03
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[1, 2, 13], none⟩,
  ⟨[1, 2, 14], some 14⟩,
  ⟨[1, 2, 15], some 16⟩,
  ⟨[1, 2, 2], some 0⟩,
  ⟨[1, 2, 2], some 10⟩,
  ⟨[1, 2, 2], some 14⟩,
  ⟨[1, 2, 2], some 16⟩,
  ⟨[1, 2, 2], none⟩,
  ⟨[1, 2, 3], some 10⟩,
  ⟨[1, 2, 3], some 14⟩,
  ⟨[1, 2, 3], none⟩,
  ⟨[1, 2, 5], some 10⟩,
  ⟨[1, 2, 5], some 14⟩,
  ⟨[1, 2, 5], some 18⟩,
  ⟨[1, 2, 6], some 10⟩,
  ⟨[1, 2, 6], some 14⟩,
  ⟨[1, 2, 6], some 16⟩,
  ⟨[1, 2, 7], none⟩,
  ⟨[1, 3], some 0⟩,
  ⟨[1, 3], some 4⟩,
  ⟨[1, 3], some 10⟩,
  ⟨[1, 3], some 14⟩,
  ⟨[1, 3], some 16⟩,
  ⟨[1, 3], some 18⟩,
  ⟨[1, 3], none⟩,
  ⟨[1, 3, 10], none⟩,
  ⟨[1, 3, 13], none⟩,
  ⟨[1, 3, 14], some 14⟩,
  ⟨[1, 3, 3], some 10⟩,
  ⟨[1, 3, 7], some 18⟩,
  ⟨[1, 3, 7], none⟩,
  ⟨[1, 3, 9], some 10⟩,
  ⟨[1, 4], some 0⟩,
  ⟨[1, 4], some 4⟩,
  ⟨[1, 4], some 10⟩,
  ⟨[1, 4], some 14⟩,
  ⟨[1, 4], some 16⟩,
  ⟨[1, 4], some 18⟩,
  ⟨[1, 4], none⟩,
  ⟨[1, 4, 10], none⟩,
  ⟨[1, 4, 11], some 14⟩,
  ⟨[1, 4, 13], some 14⟩,
  ⟨[1, 4, 13], some 18⟩,
  ⟨[1, 4, 13], none⟩,
  ⟨[1, 4, 14], some 14⟩,
  ⟨[1, 4, 3], some 10⟩,
  ⟨[1, 4, 3], some 14⟩,
  ⟨[1, 4, 7], some 16⟩,
  ⟨[1, 4, 7], some 18⟩,
  ⟨[1, 4, 9], some 10⟩,
  ⟨[1, 5], some 0⟩,
  ⟨[1, 5], some 10⟩,
  ⟨[1, 5], some 14⟩,
  ⟨[1, 5], some 16⟩,
  ⟨[1, 5], some 18⟩,
  ⟨[1, 5], none⟩,
  ⟨[1, 5, 10], some 10⟩,
  ⟨[1, 5, 10], none⟩,
  ⟨[1, 5, 11], some 14⟩,
  ⟨[1, 5, 13], none⟩,
  ⟨[1, 5, 14], some 12⟩,
  ⟨[1, 5, 14], some 14⟩,
  ⟨[1, 5, 3], some 10⟩,
  ⟨[1, 5, 3], some 14⟩
]

def indices : List Nat := [1842, 3006, 1844, 69, 1845, 1846, 5316, 70, 1053, 1848, 71, 2506, 4395, 5559, 2509, 5159, 2511, 73, 89, 90, 91, 92, 93, 94, 95, 1855, 1856, 3723, 1858, 4608, 87, 1860, 99, 100, 102, 103, 104, 105, 106, 96, 5467, 3726, 3727, 1864, 2517, 1866, 1867, 4610, 4130, 1870, 115, 116, 117, 118, 119, 120, 2520, 2521, 107, 2522, 4701, 2524, 3417, 3418]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part03
