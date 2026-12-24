import P196.FoldedDFAMonitor.Native22CoreFacts.Data

namespace Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part09
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : List Word := [
  ⟨[13, 2], some 12⟩,
  ⟨[13, 2], some 14⟩,
  ⟨[13, 2], some 16⟩,
  ⟨[13, 2], some 18⟩,
  ⟨[13, 2], none⟩,
  ⟨[13, 3], some 10⟩,
  ⟨[13, 4], some 0⟩,
  ⟨[13, 4], some 4⟩,
  ⟨[13, 4], some 10⟩,
  ⟨[13, 4], some 14⟩,
  ⟨[13, 4], some 16⟩,
  ⟨[13, 4], some 18⟩,
  ⟨[13, 4], none⟩,
  ⟨[13, 5], some 0⟩,
  ⟨[13, 5], some 8⟩,
  ⟨[13, 5], some 10⟩,
  ⟨[13, 5], some 14⟩,
  ⟨[13, 5], some 16⟩,
  ⟨[13, 5], some 18⟩,
  ⟨[13, 5], none⟩,
  ⟨[13, 6], some 14⟩,
  ⟨[13, 7], some 0⟩,
  ⟨[13, 7], some 4⟩,
  ⟨[13, 7], some 10⟩,
  ⟨[13, 7], some 12⟩,
  ⟨[13, 7], some 14⟩,
  ⟨[13, 7], some 16⟩,
  ⟨[13, 8], some 0⟩,
  ⟨[13, 8], some 10⟩,
  ⟨[13, 8], some 14⟩,
  ⟨[13, 8], some 16⟩,
  ⟨[13, 8], some 18⟩,
  ⟨[13, 8], none⟩,
  ⟨[13, 9], some 0⟩,
  ⟨[13, 9], some 8⟩,
  ⟨[13, 9], some 10⟩,
  ⟨[13, 9], some 12⟩,
  ⟨[13, 9], some 14⟩,
  ⟨[13, 9], some 16⟩,
  ⟨[13, 9], some 18⟩,
  ⟨[13, 9], none⟩,
  ⟨[13], some 0⟩,
  ⟨[13], some 2⟩,
  ⟨[13], some 4⟩,
  ⟨[13], some 6⟩,
  ⟨[13], some 8⟩,
  ⟨[13], some 10⟩,
  ⟨[13], some 12⟩,
  ⟨[13], some 14⟩,
  ⟨[13], some 16⟩,
  ⟨[13], some 18⟩,
  ⟨[13], none⟩,
  ⟨[14, 11], some 14⟩,
  ⟨[14, 13], none⟩,
  ⟨[14, 14], some 14⟩,
  ⟨[14, 2], none⟩,
  ⟨[14, 3], some 10⟩,
  ⟨[14, 7], some 0⟩,
  ⟨[14, 7], some 18⟩,
  ⟨[14], some 0⟩,
  ⟨[14], some 4⟩,
  ⟨[14], some 10⟩,
  ⟨[14], some 14⟩,
  ⟨[14], some 16⟩
]

def indices : List Nat := [2000, 265, 1251, 266, 267, 268, 1252, 1253, 1254, 269, 5339, 1255, 1256, 2001, 2002, 2003, 270, 2004, 271, 272, 273, 3987, 2627, 274, 1262, 275, 4530, 4914, 2009, 1266, 4421, 276, 1268, 277, 278, 279, 280, 281, 1269, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 2011, 1271, 3106, 1273, 1274, 295, 3502, 296, 297, 298, 299, 300]

theorem projection_exact : words = indices.map wordAt := by
  decide +kernel

theorem indices_bounded : ∀ i ∈ indices, i < totalCount := by
  decide +kernel

#print axioms projection_exact
#print axioms indices_bounded
end Agent104.DFASafety.Native22CoreFacts.ProjectionParts.Part09
