import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part21
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[5, 2, 9], some 14⟩,
  ⟨[5, 3], some 10⟩,
  ⟨[5, 3], some 14⟩,
  ⟨[5, 3], some 16⟩,
  ⟨[5, 3], some 18⟩,
  ⟨[5, 3], none⟩,
  ⟨[5, 3, 11], some 14⟩,
  ⟨[5, 3, 13], none⟩,
  ⟨[5, 3, 15], some 16⟩,
  ⟨[5, 3, 2], some 10⟩,
  ⟨[5, 3, 2], some 16⟩,
  ⟨[5, 3, 2], none⟩,
  ⟨[5, 3, 3], some 10⟩,
  ⟨[5, 4], some 0⟩,
  ⟨[5, 4], some 10⟩,
  ⟨[5, 4], some 14⟩,
  ⟨[5, 4], some 16⟩,
  ⟨[5, 4], some 18⟩,
  ⟨[5, 4], none⟩,
  ⟨[5, 4, 11], some 14⟩,
  ⟨[5, 4, 13], none⟩,
  ⟨[5, 4, 15], some 16⟩,
  ⟨[5, 4, 3], some 10⟩,
  ⟨[5, 4, 5], some 18⟩,
  ⟨[5, 5], some 0⟩,
  ⟨[5, 5], some 10⟩,
  ⟨[5, 5], some 14⟩,
  ⟨[5, 5], some 16⟩,
  ⟨[5, 5], some 18⟩,
  ⟨[5, 5], none⟩,
  ⟨[5, 5, 11], some 14⟩,
  ⟨[5, 5, 13], none⟩,
  ⟨[5, 5, 15], some 16⟩,
  ⟨[5, 5, 3], some 10⟩,
  ⟨[5, 6], some 10⟩,
  ⟨[5, 6], some 12⟩,
  ⟨[5, 6], some 14⟩,
  ⟨[5, 6], some 16⟩,
  ⟨[5, 6], some 18⟩,
  ⟨[5, 6], none⟩,
  ⟨[5, 6, 0], some 10⟩,
  ⟨[5, 6, 0], some 14⟩,
  ⟨[5, 6, 0], some 16⟩,
  ⟨[5, 6, 0], some 18⟩,
  ⟨[5, 6, 10], none⟩,
  ⟨[5, 6, 11], some 14⟩,
  ⟨[5, 6, 13], none⟩,
  ⟨[5, 6, 14], some 14⟩,
  ⟨[5, 6, 2], some 10⟩,
  ⟨[5, 6, 3], some 10⟩,
  ⟨[5, 6, 3], some 16⟩,
  ⟨[5, 6, 3], some 18⟩,
  ⟨[5, 6, 4], some 10⟩,
  ⟨[5, 6, 6], some 14⟩,
  ⟨[5, 6, 7], some 10⟩,
  ⟨[5, 6, 7], some 18⟩,
  ⟨[5, 6, 9], some 16⟩,
  ⟨[5, 7], some 0⟩,
  ⟨[5, 7], some 4⟩,
  ⟨[5, 7], some 10⟩,
  ⟨[5, 7], some 14⟩,
  ⟨[5, 7], some 16⟩,
  ⟨[5, 7], some 18⟩,
  ⟨[5, 7], none⟩
]

def indices : List Nat := [4512, 652, 653, 4223, 654, 655, 4754, 2327, 2864, 4072, 4073, 650, 1633, 656, 657, 658, 2331, 1634, 659, 3296, 2868, 2535, 4580, 3298, 660, 661, 2871, 662, 663, 664, 2872, 3299, 2874, 2875, 667, 2341, 668, 669, 670, 671, 2876, 2877, 2878, 2879, 2880, 2881, 2348, 665, 2882, 4673, 3301, 4674, 3303, 4675, 2888, 3305, 2890, 675, 677, 678, 679, 2358, 3790, 680]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part21
