import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part25
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[7], some 4⟩,
  ⟨[7], some 6⟩,
  ⟨[7], some 8⟩,
  ⟨[7], some 10⟩,
  ⟨[7], some 12⟩,
  ⟨[7], some 14⟩,
  ⟨[7], some 16⟩,
  ⟨[7], none⟩,
  ⟨[8, 11], none⟩,
  ⟨[8, 14], some 14⟩,
  ⟨[8, 15], some 16⟩,
  ⟨[8, 7], some 0⟩,
  ⟨[8, 9], some 0⟩,
  ⟨[8, 9], some 10⟩,
  ⟨[8, 9], some 14⟩,
  ⟨[8, 9], some 16⟩,
  ⟨[8, 9], some 18⟩,
  ⟨[8, 9], none⟩,
  ⟨[8], some 0⟩,
  ⟨[8], some 10⟩,
  ⟨[8], some 14⟩,
  ⟨[8], some 18⟩,
  ⟨[8], none⟩,
  ⟨[9, 1], some 10⟩,
  ⟨[9, 1], some 14⟩,
  ⟨[9, 1], some 16⟩,
  ⟨[9, 1], some 18⟩,
  ⟨[9, 1], none⟩,
  ⟨[9, 10], some 0⟩,
  ⟨[9, 10], some 10⟩,
  ⟨[9, 10], some 14⟩,
  ⟨[9, 10], some 18⟩,
  ⟨[9, 10], none⟩,
  ⟨[9, 13], some 0⟩,
  ⟨[9, 13], some 10⟩,
  ⟨[9, 13], some 14⟩,
  ⟨[9, 13], some 16⟩,
  ⟨[9, 13], some 18⟩,
  ⟨[9, 13], none⟩,
  ⟨[9, 14], some 0⟩,
  ⟨[9, 14], some 10⟩,
  ⟨[9, 14], some 14⟩,
  ⟨[9, 14], some 16⟩,
  ⟨[9, 14], some 18⟩,
  ⟨[9, 14], none⟩,
  ⟨[9, 16], some 0⟩,
  ⟨[9, 16], some 2⟩,
  ⟨[9, 16], some 4⟩,
  ⟨[9, 16], some 6⟩,
  ⟨[9, 16], some 10⟩,
  ⟨[9, 16], some 12⟩,
  ⟨[9, 16], some 14⟩,
  ⟨[9, 16], some 16⟩,
  ⟨[9, 16], some 18⟩,
  ⟨[9, 16], none⟩,
  ⟨[9, 2], some 0⟩,
  ⟨[9, 2], some 10⟩,
  ⟨[9, 2], some 16⟩,
  ⟨[9, 2], some 18⟩,
  ⟨[9, 2], none⟩,
  ⟨[9, 3], some 0⟩,
  ⟨[9, 3], some 2⟩,
  ⟨[9, 3], some 4⟩,
  ⟨[9, 3], some 6⟩
]

def indices : List Nat := [818, 819, 820, 821, 822, 823, 824, 825, 827, 2419, 828, 830, 833, 834, 5270, 835, 2948, 836, 837, 838, 839, 840, 841, 4928, 866, 3921, 867, 868, 843, 845, 4096, 2130, 846, 850, 851, 4760, 2424, 852, 853, 855, 856, 2425, 2426, 857, 858, 3924, 859, 860, 861, 862, 1730, 863, 864, 3925, 865, 869, 870, 5464, 871, 872, 876, 877, 878, 879]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part25
