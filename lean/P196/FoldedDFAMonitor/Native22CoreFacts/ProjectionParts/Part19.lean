import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part19
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[4], some 2⟩,
  ⟨[4], some 4⟩,
  ⟨[4], some 6⟩,
  ⟨[4], some 8⟩,
  ⟨[4], some 10⟩,
  ⟨[4], some 12⟩,
  ⟨[4], some 14⟩,
  ⟨[4], some 16⟩,
  ⟨[4], some 18⟩,
  ⟨[4], none⟩,
  ⟨[5, 0], some 10⟩,
  ⟨[5, 0], some 14⟩,
  ⟨[5, 0], some 16⟩,
  ⟨[5, 0], some 18⟩,
  ⟨[5, 0], none⟩,
  ⟨[5, 0, 10], none⟩,
  ⟨[5, 0, 11], some 14⟩,
  ⟨[5, 0, 13], none⟩,
  ⟨[5, 0, 15], some 16⟩,
  ⟨[5, 0, 3], some 10⟩,
  ⟨[5, 0, 6], some 14⟩,
  ⟨[5, 0, 7], some 10⟩,
  ⟨[5, 0, 9], some 14⟩,
  ⟨[5, 1], some 0⟩,
  ⟨[5, 1], some 10⟩,
  ⟨[5, 1], some 12⟩,
  ⟨[5, 1], some 14⟩,
  ⟨[5, 1], some 16⟩,
  ⟨[5, 1], some 18⟩,
  ⟨[5, 1], none⟩,
  ⟨[5, 1, 10], some 10⟩,
  ⟨[5, 1, 11], some 14⟩,
  ⟨[5, 1, 3], some 10⟩,
  ⟨[5, 1, 7], some 18⟩,
  ⟨[5, 10], some 0⟩,
  ⟨[5, 10], some 4⟩,
  ⟨[5, 10], some 10⟩,
  ⟨[5, 10], some 12⟩,
  ⟨[5, 10], some 14⟩,
  ⟨[5, 10], some 16⟩,
  ⟨[5, 10], some 18⟩,
  ⟨[5, 10], none⟩,
  ⟨[5, 10, 2], none⟩,
  ⟨[5, 10, 7], some 0⟩,
  ⟨[5, 10, 7], none⟩,
  ⟨[5, 11, 10], none⟩,
  ⟨[5, 12], some 0⟩,
  ⟨[5, 12], some 4⟩,
  ⟨[5, 12], some 10⟩,
  ⟨[5, 12], some 14⟩,
  ⟨[5, 12], some 16⟩,
  ⟨[5, 12], some 18⟩,
  ⟨[5, 12], none⟩,
  ⟨[5, 12, 11], some 14⟩,
  ⟨[5, 12, 2], none⟩,
  ⟨[5, 12, 3], some 10⟩,
  ⟨[5, 12, 7], some 0⟩,
  ⟨[5, 12, 7], some 18⟩,
  ⟨[5, 13], some 0⟩,
  ⟨[5, 13], some 4⟩,
  ⟨[5, 13], some 10⟩,
  ⟨[5, 13], some 14⟩,
  ⟨[5, 13], some 16⟩,
  ⟨[5, 13], some 18⟩
]

def indices : List Nat := [599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 2808, 2258, 1561, 2526, 2809, 3260, 2811, 3872, 639, 640, 1566, 641, 642, 643, 644, 2662, 2813, 2814, 4465, 616, 2266, 617, 2267, 618, 2268, 619, 620, 3617, 614, 615, 621, 624, 2270, 2271, 625, 2272, 3535, 626, 2817, 3264, 4466, 3619, 3620, 2277, 2822, 2823, 2824, 3268, 3621]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part19
