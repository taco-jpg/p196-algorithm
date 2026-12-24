import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part13
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[2, 15, 2], some 16⟩,
  ⟨[2, 15, 2], some 18⟩,
  ⟨[2, 15, 2], none⟩,
  ⟨[2, 15, 3], some 0⟩,
  ⟨[2, 15, 3], some 2⟩,
  ⟨[2, 15, 3], some 4⟩,
  ⟨[2, 15, 3], some 10⟩,
  ⟨[2, 15, 3], some 12⟩,
  ⟨[2, 15, 3], some 14⟩,
  ⟨[2, 15, 3], some 16⟩,
  ⟨[2, 15, 3], some 18⟩,
  ⟨[2, 15, 3], none⟩,
  ⟨[2, 15, 3, 2], some 14⟩,
  ⟨[2, 15, 3, 2], some 16⟩,
  ⟨[2, 15, 4], some 0⟩,
  ⟨[2, 15, 4], some 4⟩,
  ⟨[2, 15, 4], some 10⟩,
  ⟨[2, 15, 4], some 14⟩,
  ⟨[2, 15, 4], some 16⟩,
  ⟨[2, 15, 4], some 18⟩,
  ⟨[2, 15, 4], none⟩,
  ⟨[2, 15, 5], some 0⟩,
  ⟨[2, 15, 5], some 10⟩,
  ⟨[2, 15, 5], some 14⟩,
  ⟨[2, 15, 5], some 16⟩,
  ⟨[2, 15, 5], none⟩,
  ⟨[2, 15, 7], some 0⟩,
  ⟨[2, 15, 7], some 10⟩,
  ⟨[2, 15, 7], some 14⟩,
  ⟨[2, 15, 7], none⟩,
  ⟨[2, 15, 9], some 0⟩,
  ⟨[2, 15, 9], some 4⟩,
  ⟨[2, 15, 9], some 10⟩,
  ⟨[2, 15, 9], some 14⟩,
  ⟨[2, 15, 9], some 16⟩,
  ⟨[2, 15, 9], some 18⟩,
  ⟨[2, 15, 9], none⟩,
  ⟨[2, 16], some 8⟩,
  ⟨[2, 16, 10], none⟩,
  ⟨[2, 16, 2], none⟩,
  ⟨[2, 17, 7], none⟩,
  ⟨[2, 2], some 0⟩,
  ⟨[2, 2], some 2⟩,
  ⟨[2, 2], some 4⟩,
  ⟨[2, 2], some 10⟩,
  ⟨[2, 2], some 12⟩,
  ⟨[2, 2], some 14⟩,
  ⟨[2, 2], some 18⟩,
  ⟨[2, 2], none⟩,
  ⟨[2, 2, 0], some 18⟩,
  ⟨[2, 2, 10], some 4⟩,
  ⟨[2, 2, 10], none⟩,
  ⟨[2, 2, 11], some 12⟩,
  ⟨[2, 2, 11], some 14⟩,
  ⟨[2, 2, 13], some 0⟩,
  ⟨[2, 2, 13], some 4⟩,
  ⟨[2, 2, 13], some 16⟩,
  ⟨[2, 2, 13], none⟩,
  ⟨[2, 2, 14], some 14⟩,
  ⟨[2, 2, 2], some 10⟩,
  ⟨[2, 2, 2], some 16⟩,
  ⟨[2, 2, 2], some 18⟩,
  ⟨[2, 2, 3], some 10⟩,
  ⟨[2, 2, 3], some 14⟩
]

def indices : List Nat := [3153, 3041, 385, 388, 389, 390, 391, 4796, 392, 3530, 3439, 393, 386, 387, 3531, 4166, 3158, 3533, 3160, 3044, 2696, 3161, 3046, 4962, 5437, 3048, 394, 3052, 4907, 3055, 4413, 3163, 3058, 395, 3483, 3059, 396, 3799, 4006, 3166, 3088, 412, 413, 414, 415, 1386, 416, 417, 418, 4007, 3538, 1389, 2097, 3539, 2099, 3540, 4920, 1395, 4009, 2103, 4921, 4011, 2106, 2107]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part13
