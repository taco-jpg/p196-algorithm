import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part20
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[5, 13], none⟩,
  ⟨[5, 13, 1], none⟩,
  ⟨[5, 13, 13], none⟩,
  ⟨[5, 13, 15], some 16⟩,
  ⟨[5, 13, 2], none⟩,
  ⟨[5, 13, 3], some 10⟩,
  ⟨[5, 13, 7], some 0⟩,
  ⟨[5, 13, 7], none⟩,
  ⟨[5, 13, 9], some 14⟩,
  ⟨[5, 14], some 0⟩,
  ⟨[5, 14], some 4⟩,
  ⟨[5, 14], some 10⟩,
  ⟨[5, 14], some 14⟩,
  ⟨[5, 14], some 16⟩,
  ⟨[5, 14], some 18⟩,
  ⟨[5, 14], none⟩,
  ⟨[5, 14, 1], none⟩,
  ⟨[5, 14, 11], some 14⟩,
  ⟨[5, 14, 2], none⟩,
  ⟨[5, 14, 7], some 18⟩,
  ⟨[5, 15], some 0⟩,
  ⟨[5, 15], some 10⟩,
  ⟨[5, 15], some 14⟩,
  ⟨[5, 15], some 16⟩,
  ⟨[5, 15], some 18⟩,
  ⟨[5, 15], none⟩,
  ⟨[5, 15, 11], some 14⟩,
  ⟨[5, 15, 13], none⟩,
  ⟨[5, 15, 3], some 10⟩,
  ⟨[5, 15, 7], some 0⟩,
  ⟨[5, 15, 7], none⟩,
  ⟨[5, 16], some 0⟩,
  ⟨[5, 16], some 10⟩,
  ⟨[5, 16], some 14⟩,
  ⟨[5, 16], some 16⟩,
  ⟨[5, 16], some 18⟩,
  ⟨[5, 16], none⟩,
  ⟨[5, 16, 11], some 14⟩,
  ⟨[5, 16, 3], some 10⟩,
  ⟨[5, 16, 7], some 0⟩,
  ⟨[5, 16, 7], some 18⟩,
  ⟨[5, 16, 7], none⟩,
  ⟨[5, 2], some 10⟩,
  ⟨[5, 2], some 12⟩,
  ⟨[5, 2], some 14⟩,
  ⟨[5, 2], some 16⟩,
  ⟨[5, 2], some 18⟩,
  ⟨[5, 2], none⟩,
  ⟨[5, 2, 11], some 14⟩,
  ⟨[5, 2, 13], none⟩,
  ⟨[5, 2, 2], some 10⟩,
  ⟨[5, 2, 2], some 14⟩,
  ⟨[5, 2, 2], some 16⟩,
  ⟨[5, 2, 3], some 10⟩,
  ⟨[5, 2, 3], some 14⟩,
  ⟨[5, 2, 3], some 16⟩,
  ⟨[5, 2, 3], some 18⟩,
  ⟨[5, 2, 5], some 14⟩,
  ⟨[5, 2, 5], some 16⟩,
  ⟨[5, 2, 5], some 18⟩,
  ⟨[5, 2, 6], some 18⟩,
  ⟨[5, 2, 7], some 10⟩,
  ⟨[5, 2, 7], some 18⟩,
  ⟨[5, 2, 8], some 16⟩
]

def indices : List Nat := [627, 2827, 3875, 4665, 3800, 4346, 4882, 3273, 2832, 2289, 2290, 628, 629, 630, 631, 632, 5035, 4349, 3276, 3880, 633, 2837, 634, 635, 3278, 636, 2839, 5210, 2841, 2842, 2301, 2302, 2303, 2304, 637, 4217, 638, 2843, 4351, 2845, 3630, 2309, 645, 2847, 646, 647, 648, 649, 2848, 4065, 2850, 4575, 2852, 4067, 3634, 3635, 3636, 3637, 2858, 2859, 5452, 3639, 4670, 5038]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part20
