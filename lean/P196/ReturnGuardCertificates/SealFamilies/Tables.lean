import P196.ReturnGuardCertificates.SealFamilies.Traces

/-! Every printed fixed-block carry, including its entering bit. For
the11/17 tables the separately printed entering bit is prepended. -/

namespace PaperSealFamilies

set_option maxRecDepth 4096

def table11 (i : Fin 6) : CarryTable := match i.val with
  | 0 => ⟨0,1,0,decode "00000010",decode "0100000011110000011001100110000011110000001",decode "10100000"⟩
  | 1 => ⟨1,0,0,decode "00111101",decode "1011011100001111100010010001111100001110110",decode "01011110"⟩
  | 2 => ⟨1,0,1,decode "01011111",decode "1011100011011111011010010110111110110001110",decode "00111101"⟩
  | 3 => ⟨0,1,0,decode "00000010",decode "01000111100011100011100011110011100011110001",decode "10100000"⟩
  | 4 => ⟨1,0,0,decode "00111101",decode "10101000011100010011011100110100011100001010",decode "01011110"⟩
  | _ => ⟨1,0,1,decode "01011111",decode "11010001100101011100110111001101010011000100",decode "00111101"⟩

theorem fixed_carries11 : ∀ i : Fin 6,TableMatches 11 (phase11 i) (table11 i) := by decide

def table17 (i : Fin 6) : CarryTable := match i.val with
  | 0 => ⟨1,0,1,decode "010000110010110011111001111011",decode "101101001100110010110",decode "001011110011111001101101100001"⟩
  | 1 => ⟨0,1,0,decode "000001100100100111110011000000",decode "0111100011000111001111",decode "100000001001111100100100110000"⟩
  | 2 => ⟨0,1,0,decode "000000011101001011101100110000",decode "0111010010111011010111",decode "100000110110111010010111000000"⟩
  | 3 => ⟨0,1,0,decode "000010001001011100011011001000",decode "0110111111000011111011",decode "100011001011000111010010001000"⟩
  | 4 => ⟨0,1,0,decode "000111101101010101110100000110",decode "0101110000111100001101",decode "100100000101110101010110111100"⟩
  | _ => ⟨0,1,1,decode "001010000010100110110101111000",decode "0010110000000000001011",decode "111011110101101100101000001011"⟩

theorem fixed_carries17 : ∀ i : Fin 6,TableMatches 17 (phase17 i) (table17 i) := by decide

def table26 (i : Fin 4) : CarryTable := match i.val with
  | 0 => ⟨0,1,0,decode "001011000",decode "01001",decode "100011010"⟩
  | 1 => ⟨1,0,1,decode "010100111",decode "10110",decode "001100101"⟩
  | 2 => ⟨0,1,0,decode "001011000",decode "011111",decode "100011010"⟩
  | _ => ⟨1,0,1,decode "010100111",decode "110000",decode "001100101"⟩

theorem fixed_carries26 : ∀ i : Fin 4,TableMatches 26 (phase26 i) (table26 i) := by decide

end PaperSealFamilies
