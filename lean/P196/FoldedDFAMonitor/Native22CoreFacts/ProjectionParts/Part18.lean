import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part18
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[4, 2], some 0⟩,
  ⟨[4, 2], some 10⟩,
  ⟨[4, 2], some 14⟩,
  ⟨[4, 2], some 16⟩,
  ⟨[4, 2], some 18⟩,
  ⟨[4, 2], none⟩,
  ⟨[4, 2, 10], none⟩,
  ⟨[4, 2, 11], some 14⟩,
  ⟨[4, 2, 13], none⟩,
  ⟨[4, 2, 3], some 10⟩,
  ⟨[4, 2, 7], some 18⟩,
  ⟨[4, 3], some 0⟩,
  ⟨[4, 3], some 10⟩,
  ⟨[4, 3], some 14⟩,
  ⟨[4, 3], some 16⟩,
  ⟨[4, 3], none⟩,
  ⟨[4, 3, 10], none⟩,
  ⟨[4, 3, 13], none⟩,
  ⟨[4, 3, 3], some 10⟩,
  ⟨[4, 3, 7], some 18⟩,
  ⟨[4, 4], some 0⟩,
  ⟨[4, 4], some 10⟩,
  ⟨[4, 4], some 14⟩,
  ⟨[4, 4], some 18⟩,
  ⟨[4, 4], none⟩,
  ⟨[4, 4, 10], none⟩,
  ⟨[4, 4, 13], some 0⟩,
  ⟨[4, 4, 13], none⟩,
  ⟨[4, 4, 3], some 10⟩,
  ⟨[4, 5], some 0⟩,
  ⟨[4, 5], some 14⟩,
  ⟨[4, 5], some 16⟩,
  ⟨[4, 5], some 18⟩,
  ⟨[4, 5], none⟩,
  ⟨[4, 5, 10], none⟩,
  ⟨[4, 5, 11], some 14⟩,
  ⟨[4, 5, 2], some 16⟩,
  ⟨[4, 5, 3], some 10⟩,
  ⟨[4, 5, 3], some 16⟩,
  ⟨[4, 5, 7], some 18⟩,
  ⟨[4, 5, 8], some 10⟩,
  ⟨[4, 5, 9], some 14⟩,
  ⟨[4, 7], some 0⟩,
  ⟨[4, 7], some 10⟩,
  ⟨[4, 7], some 14⟩,
  ⟨[4, 7], some 16⟩,
  ⟨[4, 7], some 18⟩,
  ⟨[4, 7], none⟩,
  ⟨[4, 7, 10], none⟩,
  ⟨[4, 7, 11], some 14⟩,
  ⟨[4, 7, 14], some 14⟩,
  ⟨[4, 7, 7], some 18⟩,
  ⟨[4, 8], none⟩,
  ⟨[4, 8, 7], some 18⟩,
  ⟨[4, 9], some 0⟩,
  ⟨[4, 9], some 10⟩,
  ⟨[4, 9], some 14⟩,
  ⟨[4, 9], some 16⟩,
  ⟨[4, 9], some 18⟩,
  ⟨[4, 9], none⟩,
  ⟨[4, 9, 10], none⟩,
  ⟨[4, 9, 13], none⟩,
  ⟨[4, 9, 14], some 14⟩,
  ⟨[4], some 0⟩
]

def indices : List Nat := [543, 544, 545, 546, 547, 548, 2236, 3246, 2238, 2239, 3247, 551, 552, 553, 554, 555, 549, 2241, 1741, 4340, 557, 558, 559, 560, 561, 2243, 2112, 2244, 2245, 568, 570, 571, 572, 573, 562, 5370, 3249, 3169, 4746, 3251, 3252, 5570, 576, 578, 579, 580, 581, 582, 3254, 3255, 3870, 3257, 588, 5265, 592, 593, 594, 595, 596, 597, 589, 1258, 3614, 598]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part18
