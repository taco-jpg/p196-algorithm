import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part17
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[4, 11, 2], some 4⟩,
  ⟨[4, 11, 2], some 10⟩,
  ⟨[4, 11, 2], some 14⟩,
  ⟨[4, 11, 2], some 16⟩,
  ⟨[4, 11, 2], some 18⟩,
  ⟨[4, 11, 2], none⟩,
  ⟨[4, 11, 3], some 0⟩,
  ⟨[4, 11, 3], some 10⟩,
  ⟨[4, 11, 3], some 14⟩,
  ⟨[4, 11, 3], some 16⟩,
  ⟨[4, 11, 3], some 18⟩,
  ⟨[4, 11, 3], none⟩,
  ⟨[4, 11, 4], some 0⟩,
  ⟨[4, 11, 4], some 12⟩,
  ⟨[4, 11, 4], some 14⟩,
  ⟨[4, 11, 4], some 16⟩,
  ⟨[4, 11, 4], some 18⟩,
  ⟨[4, 11, 4], none⟩,
  ⟨[4, 11, 5], some 10⟩,
  ⟨[4, 11, 5], some 14⟩,
  ⟨[4, 11, 5], some 16⟩,
  ⟨[4, 11, 5], some 18⟩,
  ⟨[4, 11, 5], none⟩,
  ⟨[4, 11, 7], some 0⟩,
  ⟨[4, 11, 7], some 10⟩,
  ⟨[4, 11, 7], some 14⟩,
  ⟨[4, 11, 7], some 16⟩,
  ⟨[4, 11, 7], some 18⟩,
  ⟨[4, 11, 7], none⟩,
  ⟨[4, 11, 9], some 0⟩,
  ⟨[4, 11, 9], some 10⟩,
  ⟨[4, 11, 9], some 14⟩,
  ⟨[4, 11, 9], some 16⟩,
  ⟨[4, 11, 9], some 18⟩,
  ⟨[4, 11, 9], none⟩,
  ⟨[4, 13], some 0⟩,
  ⟨[4, 13], some 10⟩,
  ⟨[4, 13], some 12⟩,
  ⟨[4, 13], some 14⟩,
  ⟨[4, 13], some 16⟩,
  ⟨[4, 13], some 18⟩,
  ⟨[4, 13], none⟩,
  ⟨[4, 13, 10], some 0⟩,
  ⟨[4, 13, 11], some 14⟩,
  ⟨[4, 13, 13], none⟩,
  ⟨[4, 13, 2], some 14⟩,
  ⟨[4, 13, 2], none⟩,
  ⟨[4, 13, 3], some 10⟩,
  ⟨[4, 13, 4], some 0⟩,
  ⟨[4, 13, 4], some 10⟩,
  ⟨[4, 13, 7], some 0⟩,
  ⟨[4, 13, 7], none⟩,
  ⟨[4, 13, 9], some 14⟩,
  ⟨[4, 14], some 0⟩,
  ⟨[4, 14], some 10⟩,
  ⟨[4, 14], some 14⟩,
  ⟨[4, 14], some 16⟩,
  ⟨[4, 14], some 18⟩,
  ⟨[4, 14], none⟩,
  ⟨[4, 14, 11], some 14⟩,
  ⟨[4, 14, 13], none⟩,
  ⟨[4, 14, 2], none⟩,
  ⟨[4, 14, 3], some 10⟩,
  ⟨[4, 14, 7], some 18⟩
]

def indices : List Nat := [2198, 2199, 2200, 5235, 5513, 509, 2203, 510, 511, 4040, 4041, 2206, 2207, 3848, 4196, 3850, 3851, 2212, 4874, 5109, 5144, 4934, 512, 513, 3855, 3856, 3857, 3858, 3773, 1843, 2121, 4815, 4201, 4877, 514, 526, 527, 528, 529, 530, 531, 532, 2223, 4398, 2224, 2225, 2226, 2124, 2227, 5568, 4936, 3812, 3864, 2231, 533, 534, 535, 536, 537, 4745, 2233, 1535, 2234, 3866]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part17
