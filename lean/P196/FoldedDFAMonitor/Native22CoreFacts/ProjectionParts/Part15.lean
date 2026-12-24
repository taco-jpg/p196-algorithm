import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part15
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[2, 9, 10], none⟩,
  ⟨[2, 9, 11], some 14⟩,
  ⟨[2, 9, 13], none⟩,
  ⟨[2, 9, 3], some 10⟩,
  ⟨[2, 9, 7], some 18⟩,
  ⟨[2, 9, 9], some 14⟩,
  ⟨[2], some 0⟩,
  ⟨[2], some 2⟩,
  ⟨[2], some 10⟩,
  ⟨[2], some 12⟩,
  ⟨[2], some 14⟩,
  ⟨[2], some 16⟩,
  ⟨[2], some 18⟩,
  ⟨[2], none⟩,
  ⟨[3, 0, 7], some 16⟩,
  ⟨[3, 1, 10], none⟩,
  ⟨[3, 1, 13], none⟩,
  ⟨[3, 10], some 0⟩,
  ⟨[3, 10], some 10⟩,
  ⟨[3, 10], none⟩,
  ⟨[3, 10, 3], some 10⟩,
  ⟨[3, 11], some 14⟩,
  ⟨[3, 11, 9], some 14⟩,
  ⟨[3, 13], none⟩,
  ⟨[3, 13, 11], some 14⟩,
  ⟨[3, 14], some 4⟩,
  ⟨[3, 14], some 14⟩,
  ⟨[3, 14], some 16⟩,
  ⟨[3, 14], none⟩,
  ⟨[3, 2, 10], none⟩,
  ⟨[3, 3], some 10⟩,
  ⟨[3, 5, 10], none⟩,
  ⟨[3, 6], some 12⟩,
  ⟨[3, 6, 10], some 0⟩,
  ⟨[3, 6, 10], none⟩,
  ⟨[3, 6, 14], some 14⟩,
  ⟨[3, 6, 3], some 14⟩,
  ⟨[3, 6, 7], some 10⟩,
  ⟨[3, 6, 9], some 18⟩,
  ⟨[3, 7], some 18⟩,
  ⟨[3, 7, 9], some 14⟩,
  ⟨[3, 9], some 10⟩,
  ⟨[3, 9], some 14⟩,
  ⟨[3, 9], some 16⟩,
  ⟨[3, 9], some 18⟩,
  ⟨[3, 9, 11], some 14⟩,
  ⟨[3, 9, 13], none⟩,
  ⟨[3, 9, 9], some 14⟩,
  ⟨[3], some 0⟩,
  ⟨[3], some 4⟩,
  ⟨[3], some 10⟩,
  ⟨[3], some 14⟩,
  ⟨[3], some 16⟩,
  ⟨[3], some 18⟩,
  ⟨[3], none⟩,
  ⟨[4, 0], some 0⟩,
  ⟨[4, 0], some 10⟩,
  ⟨[4, 0], some 14⟩,
  ⟨[4, 0], some 16⟩,
  ⟨[4, 0], some 18⟩,
  ⟨[4, 0], none⟩,
  ⟨[4, 0, 10], none⟩,
  ⟨[4, 0, 11], some 14⟩,
  ⟨[4, 0, 13], none⟩
]

def indices : List Nat := [2140, 4319, 2142, 5457, 3413, 2143, 453, 454, 455, 456, 457, 458, 459, 460, 3192, 2145, 2146, 461, 462, 464, 2147, 465, 3819, 466, 3820, 1448, 467, 1449, 1450, 468, 469, 3195, 474, 4804, 472, 4321, 4979, 3199, 5026, 475, 3201, 482, 483, 484, 485, 4029, 480, 2158, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 2159, 3203, 2161]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part15
