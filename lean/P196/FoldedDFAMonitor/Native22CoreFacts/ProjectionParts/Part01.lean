import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part01
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[1, 11], some 0⟩,
  ⟨[1, 11], some 10⟩,
  ⟨[1, 11], some 12⟩,
  ⟨[1, 11], some 14⟩,
  ⟨[1, 11], some 16⟩,
  ⟨[1, 11], some 18⟩,
  ⟨[1, 11], none⟩,
  ⟨[1, 11, 10], none⟩,
  ⟨[1, 11, 11], some 14⟩,
  ⟨[1, 11, 14], some 14⟩,
  ⟨[1, 11, 2], none⟩,
  ⟨[1, 11, 3], some 10⟩,
  ⟨[1, 11, 7], some 0⟩,
  ⟨[1, 11, 7], some 18⟩,
  ⟨[1, 11, 7], none⟩,
  ⟨[1, 13], some 0⟩,
  ⟨[1, 13], some 4⟩,
  ⟨[1, 13], some 10⟩,
  ⟨[1, 13], some 14⟩,
  ⟨[1, 13], some 16⟩,
  ⟨[1, 13], some 18⟩,
  ⟨[1, 13], none⟩,
  ⟨[1, 13, 10], none⟩,
  ⟨[1, 13, 13], none⟩,
  ⟨[1, 13, 14], some 12⟩,
  ⟨[1, 13, 14], some 14⟩,
  ⟨[1, 13, 14], some 16⟩,
  ⟨[1, 13, 14], none⟩,
  ⟨[1, 13, 2], none⟩,
  ⟨[1, 13, 3], some 10⟩,
  ⟨[1, 13, 7], some 18⟩,
  ⟨[1, 13, 7], none⟩,
  ⟨[1, 13, 9], some 0⟩,
  ⟨[1, 13, 9], some 10⟩,
  ⟨[1, 13, 9], some 14⟩,
  ⟨[1, 13, 9], none⟩,
  ⟨[1, 14], some 0⟩,
  ⟨[1, 14], some 4⟩,
  ⟨[1, 14], some 8⟩,
  ⟨[1, 14], some 10⟩,
  ⟨[1, 14], some 14⟩,
  ⟨[1, 14], some 16⟩,
  ⟨[1, 14], some 18⟩,
  ⟨[1, 14], none⟩,
  ⟨[1, 14, 10], none⟩,
  ⟨[1, 14, 11], some 14⟩,
  ⟨[1, 14, 13], none⟩,
  ⟨[1, 14, 14], some 14⟩,
  ⟨[1, 14, 2], none⟩,
  ⟨[1, 14, 3], some 10⟩,
  ⟨[1, 14, 7], some 0⟩,
  ⟨[1, 14, 7], some 18⟩,
  ⟨[1, 14, 9], some 0⟩,
  ⟨[1, 14, 9], some 10⟩,
  ⟨[1, 14, 9], some 14⟩,
  ⟨[1, 14, 9], some 18⟩,
  ⟨[1, 14, 9], none⟩,
  ⟨[1, 15], some 0⟩,
  ⟨[1, 15], some 10⟩,
  ⟨[1, 15], some 14⟩,
  ⟨[1, 15], some 16⟩,
  ⟨[1, 15], some 18⟩,
  ⟨[1, 15], none⟩,
  ⟨[1, 15, 1], some 4⟩
]

def indices : List Nat := [26, 27, 28, 29, 30, 31, 32, 25, 2448, 2449, 1765, 1766, 3363, 3364, 3365, 971, 33, 34, 35, 36, 37, 38, 1770, 1771, 4103, 3367, 3368, 3369, 1776, 1777, 4763, 4381, 1780, 1781, 3698, 1783, 39, 986, 40, 41, 42, 43, 44, 45, 1784, 4764, 1786, 2461, 991, 1788, 4495, 5044, 1791, 1792, 997, 5246, 1794, 1795, 46, 47, 48, 49, 50, 3377]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part01
