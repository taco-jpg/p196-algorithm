import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

namespace Agent104.DFASafety.Native22CoreFacts.WordData.Part43
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def words : Array Word := #[
  ⟨[7, 16, 15, 12, 7], some 2⟩,
  ⟨[6, 11, 7], some 4⟩,
  ⟨[9, 2, 6], some 16⟩,
  ⟨[4, 4, 15, 8, 18, 9], some 12⟩,
  ⟨[7, 16, 15, 12, 12, 9, 5], none⟩,
  ⟨[4, 9, 12, 14], some 14⟩,
  ⟨[4, 4, 13, 14, 7], none⟩,
  ⟨[16, 18, 6, 15, 1], none⟩,
  ⟨[15, 5, 2], none⟩,
  ⟨[4, 11, 2], some 18⟩,
  ⟨[2, 2, 7, 14, 8, 9], some 16⟩,
  ⟨[16, 18, 6, 6, 15, 3], some 2⟩,
  ⟨[13, 14, 7, 16], none⟩,
  ⟨[2, 2, 6, 17, 3], none⟩,
  ⟨[8, 9, 3, 7, 10], none⟩,
  ⟨[7, 12, 10], none⟩,
  ⟨[11, 0, 7, 7, 1, 8], none⟩,
  ⟨[8, 9, 3, 3, 7, 11], some 10⟩,
  ⟨[6, 17, 3, 8], none⟩,
  ⟨[1, 1, 3, 8, 11], none⟩,
  ⟨[17, 1, 2, 14], some 14⟩,
  ⟨[16, 14], some 14⟩,
  ⟨[5, 10, 3, 3, 10, 13], none⟩,
  ⟨[17, 1, 11, 10, 15, 14], none⟩,
  ⟨[3, 8, 11, 13], none⟩,
  ⟨[10, 0, 3, 5], some 6⟩,
  ⟨[8, 10, 10, 16], some 16⟩,
  ⟨[2, 15, 1, 1, 15, 6], none⟩,
  ⟨[8, 10, 15, 4, 17, 16], none⟩,
  ⟨[12, 14, 15], some 16⟩,
  ⟨[9, 10, 2, 3], none⟩,
  ⟨[17, 11, 8, 8], none⟩,
  ⟨[1, 7, 10, 10, 7, 3], none⟩,
  ⟨[4, 5, 7, 12, 8, 8], none⟩,
  ⟨[6, 7, 7], some 18⟩,
  ⟨[18, 1, 10], some 2⟩,
  ⟨[8, 15, 13, 13], none⟩,
  ⟨[10, 6, 13, 6, 1], some 2⟩,
  ⟨[13, 1, 6, 6, 2], some 6⟩,
  ⟨[9, 0, 15], some 0⟩,
  ⟨[17, 16, 15], some 16⟩,
  ⟨[9, 16, 15, 0, 10], none⟩,
  ⟨[6, 10, 12, 12, 10], some 12⟩,
  ⟨[4, 10, 7], some 0⟩,
  ⟨[8, 18, 7], some 8⟩,
  ⟨[4, 18, 7, 0, 5], none⟩,
  ⟨[15, 13, 8, 4, 6], none⟩,
  ⟨[2, 5, 3], some 10⟩,
  ⟨[4, 9, 3], some 14⟩,
  ⟨[2, 9, 3, 10, 2], none⟩,
  ⟨[7, 16, 13, 11, 12], none⟩,
  ⟨[1, 2, 11], some 14⟩,
  ⟨[2, 4, 11], some 16⟩,
  ⟨[1, 4, 11, 14, 10], none⟩,
  ⟨[16, 18, 13, 7], some 14⟩,
  ⟨[1, 2, 5], some 18⟩,
  ⟨[10, 3, 8, 6], some 4⟩,
  ⟨[8, 9, 6, 13], some 16⟩,
  ⟨[9, 13, 4, 2], none⟩,
  ⟨[17, 1, 5, 17], none⟩,
  ⟨[18, 13, 0], some 2⟩,
  ⟨[8, 10, 12, 8], none⟩,
  ⟨[9, 6, 10], some 0⟩,
  ⟨[17, 2, 9], some 18⟩,
  ⟨[4, 13, 4], some 10⟩,
  ⟨[8, 11, 9], some 8⟩,
  ⟨[4, 5, 9], some 14⟩
]

theorem word_count : words.size = 67 := by
  decide +kernel

#print axioms word_count
end Agent104.DFASafety.Native22CoreFacts.WordData.Part43
