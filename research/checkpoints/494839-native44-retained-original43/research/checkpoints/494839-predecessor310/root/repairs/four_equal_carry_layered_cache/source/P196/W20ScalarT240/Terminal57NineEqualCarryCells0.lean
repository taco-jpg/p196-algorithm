import P196.W20ScalarT240.Terminal57NineEqualCarryData
namespace W20ScalarT240.Terminal57NineEqualCarryReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
private theorem cached_58_ : row58 0=[16,18,11,15,2,5,9] := by
  rfl
private theorem cached_59_0 : row59 0 0=[15,16,11,8,8,7,14] := by
  unfold row59
  rw [cached_58_]
  rfl
private theorem cached_59_1 : row59 0 1=[15,16,11,8,8,7,15] := by
  unfold row59
  rw [cached_58_]
  rfl
private theorem cached_60_00 : row60 0 0 0=[11,14,3,17,16,15,8] := by
  unfold row60
  rw [cached_59_0]
  rfl
private theorem cached_60_01 : row60 0 0 1=[11,14,3,17,16,15,9] := by
  unfold row60
  rw [cached_59_0]
  rfl
private theorem cached_60_10 : row60 0 1 0=[11,14,3,17,16,15,10] := by
  unfold row60
  rw [cached_59_1]
  rfl
private theorem cached_60_11 : row60 0 1 1=[11,14,3,17,16,15,11] := by
  unfold row60
  rw [cached_59_1]
  rfl
private theorem cached_61_000 : row61 0 0 0 0=[7,8,11,15,13,14] := by
  unfold row61
  rw [cached_60_00]
  rfl
private theorem cached_61_001 : row61 0 0 0 1=[7,8,11,15,13,14] := by
  unfold row61
  rw [cached_60_00]
  rfl
private theorem cached_61_010 : row61 0 0 1 0=[7,8,11,15,13,5] := by
  unfold row61
  rw [cached_60_01]
  rfl
private theorem cached_61_011 : row61 0 0 1 1=[7,8,11,15,13,6] := by
  unfold row61
  rw [cached_60_01]
  rfl
private theorem cached_61_100 : row61 0 1 0 0=[7,8,11,15,13,7] := by
  unfold row61
  rw [cached_60_10]
  rfl
private theorem cached_61_101 : row61 0 1 0 1=[7,8,11,15,13,7] := by
  unfold row61
  rw [cached_60_10]
  rfl
private theorem cached_61_110 : row61 0 1 1 0=[7,8,11,15,13,8] := by
  unfold row61
  rw [cached_60_11]
  rfl
private theorem cached_61_111 : row61 0 1 1 1=[7,8,11,15,13,8] := by
  unfold row61
  rw [cached_60_11]
  rfl
private theorem cached_62_0000 : row62 0 0 0 0 0=[15,17,3,12,8,9] := by
  unfold row62
  rw [cached_61_000]
  rfl
private theorem cached_62_0001 : row62 0 0 0 0 1=[15,17,3,12,8,10] := by
  unfold row62
  rw [cached_61_000]
  rfl
private theorem cached_62_0010 : row62 0 0 0 1 0=[15,17,3,12,8,9] := by
  unfold row62
  rw [cached_61_001]
  rfl
private theorem cached_62_0011 : row62 0 0 0 1 1=[15,17,3,12,8,10] := by
  unfold row62
  rw [cached_61_001]
  rfl
private theorem cached_62_0100 : row62 0 0 1 0 0=[15,17,3,12,7,11] := by
  unfold row62
  rw [cached_61_010]
  rfl
private theorem cached_62_0101 : row62 0 0 1 0 1=[15,17,3,12,7,12] := by
  unfold row62
  rw [cached_61_010]
  rfl
private theorem cached_62_0110 : row62 0 0 1 1 0=[15,17,3,12,7,13] := by
  unfold row62
  rw [cached_61_011]
  rfl
private theorem cached_62_0111 : row62 0 0 1 1 1=[15,17,3,12,7,14] := by
  unfold row62
  rw [cached_61_011]
  rfl
private theorem cached_62_1000 : row62 0 1 0 0 0=[15,17,3,12,7,15] := by
  unfold row62
  rw [cached_61_100]
  rfl
private theorem cached_62_1001 : row62 0 1 0 0 1=[15,17,3,12,7,16] := by
  unfold row62
  rw [cached_61_100]
  rfl
private theorem cached_62_1010 : row62 0 1 0 1 0=[15,17,3,12,7,15] := by
  unfold row62
  rw [cached_61_101]
  rfl
private theorem cached_62_1011 : row62 0 1 0 1 1=[15,17,3,12,7,16] := by
  unfold row62
  rw [cached_61_101]
  rfl
private theorem cached_62_1100 : row62 0 1 1 0 0=[15,17,3,12,7,17] := by
  unfold row62
  rw [cached_61_110]
  rfl
private theorem cached_62_1101 : row62 0 1 1 0 1=[15,17,3,12,7,18] := by
  unfold row62
  rw [cached_61_110]
  rfl
private theorem cached_62_1110 : row62 0 1 1 1 0=[15,17,3,12,7,17] := by
  unfold row62
  rw [cached_61_111]
  rfl
private theorem cached_62_1111 : row62 0 1 1 1 1=[15,17,3,12,7,18] := by
  unfold row62
  rw [cached_61_111]
  rfl
private theorem cached_63_00000 : row63 0 0 0 0 0 0=[7,14,11,6,11,17] := by
  unfold row63
  rw [cached_62_0000]
  rfl
private theorem cached_63_00001 : row63 0 0 0 0 0 1=[7,14,11,6,11,18] := by
  unfold row63
  rw [cached_62_0000]
  rfl
private theorem cached_63_00010 : row63 0 0 0 0 1 0=[7,14,11,6,11,9] := by
  unfold row63
  rw [cached_62_0001]
  rfl
private theorem cached_63_00011 : row63 0 0 0 0 1 1=[7,14,11,6,11,9] := by
  unfold row63
  rw [cached_62_0001]
  rfl
private theorem cached_63_00100 : row63 0 0 0 1 0 0=[7,14,11,6,11,17] := by
  unfold row63
  rw [cached_62_0010]
  rfl
private theorem cached_63_00101 : row63 0 0 0 1 0 1=[7,14,11,6,11,18] := by
  unfold row63
  rw [cached_62_0010]
  rfl
private theorem cached_63_00110 : row63 0 0 0 1 1 0=[7,14,11,6,11,9] := by
  unfold row63
  rw [cached_62_0011]
  rfl
private theorem cached_63_00111 : row63 0 0 0 1 1 1=[7,14,11,6,11,9] := by
  unfold row63
  rw [cached_62_0011]
  rfl
private theorem cached_63_01000 : row63 0 0 1 0 0 0=[7,14,11,6,10,9] := by
  unfold row63
  rw [cached_62_0100]
  rfl
private theorem cached_63_01001 : row63 0 0 1 0 0 1=[7,14,11,6,10,9] := by
  unfold row63
  rw [cached_62_0100]
  rfl
private theorem cached_63_01010 : row63 0 0 1 0 1 0=[7,14,11,6,10,10] := by
  unfold row63
  rw [cached_62_0101]
  rfl
private theorem cached_63_01011 : row63 0 0 1 0 1 1=[7,14,11,6,10,10] := by
  unfold row63
  rw [cached_62_0101]
  rfl
private theorem cached_63_01100 : row63 0 0 1 1 0 0=[7,14,11,6,10,11] := by
  unfold row63
  rw [cached_62_0110]
  rfl
private theorem cached_63_01101 : row63 0 0 1 1 0 1=[7,14,11,6,10,11] := by
  unfold row63
  rw [cached_62_0110]
  rfl
private theorem cached_63_01110 : row63 0 0 1 1 1 0=[7,14,11,6,10,12] := by
  unfold row63
  rw [cached_62_0111]
  rfl
private theorem cached_63_01111 : row63 0 0 1 1 1 1=[7,14,11,6,10,12] := by
  unfold row63
  rw [cached_62_0111]
  rfl
private theorem cached_63_10000 : row63 0 1 0 0 0 0=[7,14,11,6,10,13] := by
  unfold row63
  rw [cached_62_1000]
  rfl
private theorem cached_63_10001 : row63 0 1 0 0 0 1=[7,14,11,6,10,13] := by
  unfold row63
  rw [cached_62_1000]
  rfl
private theorem cached_63_10010 : row63 0 1 0 0 1 0=[7,14,11,6,10,14] := by
  unfold row63
  rw [cached_62_1001]
  rfl
private theorem cached_63_10011 : row63 0 1 0 0 1 1=[7,14,11,6,10,14] := by
  unfold row63
  rw [cached_62_1001]
  rfl
private theorem cached_63_10100 : row63 0 1 0 1 0 0=[7,14,11,6,10,13] := by
  unfold row63
  rw [cached_62_1010]
  rfl
private theorem cached_63_10101 : row63 0 1 0 1 0 1=[7,14,11,6,10,13] := by
  unfold row63
  rw [cached_62_1010]
  rfl
private theorem cached_63_10110 : row63 0 1 0 1 1 0=[7,14,11,6,10,14] := by
  unfold row63
  rw [cached_62_1011]
  rfl
private theorem cached_63_10111 : row63 0 1 0 1 1 1=[7,14,11,6,10,14] := by
  unfold row63
  rw [cached_62_1011]
  rfl
private theorem cached_63_11000 : row63 0 1 1 0 0 0=[7,14,11,6,10,15] := by
  unfold row63
  rw [cached_62_1100]
  rfl
private theorem cached_63_11001 : row63 0 1 1 0 0 1=[7,14,11,6,10,15] := by
  unfold row63
  rw [cached_62_1100]
  rfl
private theorem cached_63_11010 : row63 0 1 1 0 1 0=[7,14,11,6,10,16] := by
  unfold row63
  rw [cached_62_1101]
  rfl
private theorem cached_63_11011 : row63 0 1 1 0 1 1=[7,14,11,6,10,16] := by
  unfold row63
  rw [cached_62_1101]
  rfl
private theorem cached_63_11100 : row63 0 1 1 1 0 0=[7,14,11,6,10,15] := by
  unfold row63
  rw [cached_62_1110]
  rfl
private theorem cached_63_11101 : row63 0 1 1 1 0 1=[7,14,11,6,10,15] := by
  unfold row63
  rw [cached_62_1110]
  rfl
private theorem cached_63_11110 : row63 0 1 1 1 1 0=[7,14,11,6,10,16] := by
  unfold row63
  rw [cached_62_1111]
  rfl
private theorem cached_63_11111 : row63 0 1 1 1 1 1=[7,14,11,6,10,16] := by
  unfold row63
  rw [cached_62_1111]
  rfl
private theorem cached_64_000000 : row64 0 0 0 0 0 0 0=[15,9,3,14,3,15] := by
  unfold row64
  rw [cached_63_00000]
  rfl
private theorem cached_64_000001 : row64 0 0 0 0 0 0 1=[15,9,3,14,3,16] := by
  unfold row64
  rw [cached_63_00000]
  rfl
private theorem cached_64_000010 : row64 0 0 0 0 0 1 0=[15,9,3,14,3,17] := by
  unfold row64
  rw [cached_63_00001]
  rfl
private theorem cached_64_000011 : row64 0 0 0 0 0 1 1=[15,9,3,14,3,18] := by
  unfold row64
  rw [cached_63_00001]
  rfl
private theorem cached_64_000100 : row64 0 0 0 0 1 0 0=[15,9,3,14,2,9] := by
  unfold row64
  rw [cached_63_00010]
  rfl
private theorem cached_64_000101 : row64 0 0 0 0 1 0 1=[15,9,3,14,3,0] := by
  unfold row64
  rw [cached_63_00010]
  rfl
private theorem cached_64_000110 : row64 0 0 0 0 1 1 0=[15,9,3,14,2,9] := by
  unfold row64
  rw [cached_63_00011]
  rfl
private theorem cached_64_000111 : row64 0 0 0 0 1 1 1=[15,9,3,14,3,0] := by
  unfold row64
  rw [cached_63_00011]
  rfl
private theorem cached_64_001000 : row64 0 0 0 1 0 0 0=[15,9,3,14,3,15] := by
  unfold row64
  rw [cached_63_00100]
  rfl
private theorem cached_64_001001 : row64 0 0 0 1 0 0 1=[15,9,3,14,3,16] := by
  unfold row64
  rw [cached_63_00100]
  rfl
private theorem cached_64_001010 : row64 0 0 0 1 0 1 0=[15,9,3,14,3,17] := by
  unfold row64
  rw [cached_63_00101]
  rfl
private theorem cached_64_001011 : row64 0 0 0 1 0 1 1=[15,9,3,14,3,18] := by
  unfold row64
  rw [cached_63_00101]
  rfl
private theorem cached_64_001100 : row64 0 0 0 1 1 0 0=[15,9,3,14,2,9] := by
  unfold row64
  rw [cached_63_00110]
  rfl
private theorem cached_64_001101 : row64 0 0 0 1 1 0 1=[15,9,3,14,3,0] := by
  unfold row64
  rw [cached_63_00110]
  rfl
private theorem cached_64_001110 : row64 0 0 0 1 1 1 0=[15,9,3,14,2,9] := by
  unfold row64
  rw [cached_63_00111]
  rfl
private theorem cached_64_001111 : row64 0 0 0 1 1 1 1=[15,9,3,14,3,0] := by
  unfold row64
  rw [cached_63_00111]
  rfl
private theorem cached_64_010000 : row64 0 0 1 0 0 0 0=[15,9,3,14,0,9] := by
  unfold row64
  rw [cached_63_01000]
  rfl
private theorem cached_64_010001 : row64 0 0 1 0 0 0 1=[15,9,3,14,1,0] := by
  unfold row64
  rw [cached_63_01000]
  rfl
private theorem cached_64_010010 : row64 0 0 1 0 0 1 0=[15,9,3,14,0,9] := by
  unfold row64
  rw [cached_63_01001]
  rfl
private theorem cached_64_010011 : row64 0 0 1 0 0 1 1=[15,9,3,14,1,0] := by
  unfold row64
  rw [cached_63_01001]
  rfl
private theorem cached_64_010100 : row64 0 0 1 0 1 0 0=[15,9,3,14,1,1] := by
  unfold row64
  rw [cached_63_01010]
  rfl
private theorem cached_64_010101 : row64 0 0 1 0 1 0 1=[15,9,3,14,1,2] := by
  unfold row64
  rw [cached_63_01010]
  rfl
private theorem cached_64_010110 : row64 0 0 1 0 1 1 0=[15,9,3,14,1,1] := by
  unfold row64
  rw [cached_63_01011]
  rfl
private theorem cached_64_010111 : row64 0 0 1 0 1 1 1=[15,9,3,14,1,2] := by
  unfold row64
  rw [cached_63_01011]
  rfl
private theorem cached_64_011000 : row64 0 0 1 1 0 0 0=[15,9,3,14,1,3] := by
  unfold row64
  rw [cached_63_01100]
  rfl
private theorem cached_64_011001 : row64 0 0 1 1 0 0 1=[15,9,3,14,1,4] := by
  unfold row64
  rw [cached_63_01100]
  rfl
private theorem cached_64_011010 : row64 0 0 1 1 0 1 0=[15,9,3,14,1,3] := by
  unfold row64
  rw [cached_63_01101]
  rfl
private theorem cached_64_011011 : row64 0 0 1 1 0 1 1=[15,9,3,14,1,4] := by
  unfold row64
  rw [cached_63_01101]
  rfl
private theorem cached_64_011100 : row64 0 0 1 1 1 0 0=[15,9,3,14,1,5] := by
  unfold row64
  rw [cached_63_01110]
  rfl
private theorem cached_64_011101 : row64 0 0 1 1 1 0 1=[15,9,3,14,1,6] := by
  unfold row64
  rw [cached_63_01110]
  rfl
private theorem cached_64_011110 : row64 0 0 1 1 1 1 0=[15,9,3,14,1,5] := by
  unfold row64
  rw [cached_63_01111]
  rfl
private theorem cached_64_011111 : row64 0 0 1 1 1 1 1=[15,9,3,14,1,6] := by
  unfold row64
  rw [cached_63_01111]
  rfl
private theorem cached_64_100000 : row64 0 1 0 0 0 0 0=[15,9,3,14,1,7] := by
  unfold row64
  rw [cached_63_10000]
  rfl
private theorem cached_64_100001 : row64 0 1 0 0 0 0 1=[15,9,3,14,1,8] := by
  unfold row64
  rw [cached_63_10000]
  rfl
private theorem cached_64_100010 : row64 0 1 0 0 0 1 0=[15,9,3,14,1,7] := by
  unfold row64
  rw [cached_63_10001]
  rfl
private theorem cached_64_100011 : row64 0 1 0 0 0 1 1=[15,9,3,14,1,8] := by
  unfold row64
  rw [cached_63_10001]
  rfl
private theorem cached_64_100100 : row64 0 1 0 0 1 0 0=[15,9,3,14,1,9] := by
  unfold row64
  rw [cached_63_10010]
  rfl
private theorem cached_64_100101 : row64 0 1 0 0 1 0 1=[15,9,3,14,1,10] := by
  unfold row64
  rw [cached_63_10010]
  rfl
private theorem cached_64_100110 : row64 0 1 0 0 1 1 0=[15,9,3,14,1,9] := by
  unfold row64
  rw [cached_63_10011]
  rfl
private theorem cached_64_100111 : row64 0 1 0 0 1 1 1=[15,9,3,14,1,10] := by
  unfold row64
  rw [cached_63_10011]
  rfl
private theorem cached_64_101000 : row64 0 1 0 1 0 0 0=[15,9,3,14,1,7] := by
  unfold row64
  rw [cached_63_10100]
  rfl
private theorem cached_64_101001 : row64 0 1 0 1 0 0 1=[15,9,3,14,1,8] := by
  unfold row64
  rw [cached_63_10100]
  rfl
private theorem cached_64_101010 : row64 0 1 0 1 0 1 0=[15,9,3,14,1,7] := by
  unfold row64
  rw [cached_63_10101]
  rfl
private theorem cached_64_101011 : row64 0 1 0 1 0 1 1=[15,9,3,14,1,8] := by
  unfold row64
  rw [cached_63_10101]
  rfl
private theorem cached_64_101100 : row64 0 1 0 1 1 0 0=[15,9,3,14,1,9] := by
  unfold row64
  rw [cached_63_10110]
  rfl
private theorem cached_64_101101 : row64 0 1 0 1 1 0 1=[15,9,3,14,1,10] := by
  unfold row64
  rw [cached_63_10110]
  rfl
private theorem cached_64_101110 : row64 0 1 0 1 1 1 0=[15,9,3,14,1,9] := by
  unfold row64
  rw [cached_63_10111]
  rfl
private theorem cached_64_101111 : row64 0 1 0 1 1 1 1=[15,9,3,14,1,10] := by
  unfold row64
  rw [cached_63_10111]
  rfl
private theorem cached_64_110000 : row64 0 1 1 0 0 0 0=[15,9,3,14,1,11] := by
  unfold row64
  rw [cached_63_11000]
  rfl
private theorem cached_64_110001 : row64 0 1 1 0 0 0 1=[15,9,3,14,1,12] := by
  unfold row64
  rw [cached_63_11000]
  rfl
private theorem cached_64_110010 : row64 0 1 1 0 0 1 0=[15,9,3,14,1,11] := by
  unfold row64
  rw [cached_63_11001]
  rfl
private theorem cached_64_110011 : row64 0 1 1 0 0 1 1=[15,9,3,14,1,12] := by
  unfold row64
  rw [cached_63_11001]
  rfl
private theorem cached_64_110100 : row64 0 1 1 0 1 0 0=[15,9,3,14,1,13] := by
  unfold row64
  rw [cached_63_11010]
  rfl
private theorem cached_64_110101 : row64 0 1 1 0 1 0 1=[15,9,3,14,1,14] := by
  unfold row64
  rw [cached_63_11010]
  rfl
private theorem cached_64_110110 : row64 0 1 1 0 1 1 0=[15,9,3,14,1,13] := by
  unfold row64
  rw [cached_63_11011]
  rfl
private theorem cached_64_110111 : row64 0 1 1 0 1 1 1=[15,9,3,14,1,14] := by
  unfold row64
  rw [cached_63_11011]
  rfl
private theorem cached_64_111000 : row64 0 1 1 1 0 0 0=[15,9,3,14,1,11] := by
  unfold row64
  rw [cached_63_11100]
  rfl
private theorem cached_64_111001 : row64 0 1 1 1 0 0 1=[15,9,3,14,1,12] := by
  unfold row64
  rw [cached_63_11100]
  rfl
private theorem cached_64_111010 : row64 0 1 1 1 0 1 0=[15,9,3,14,1,11] := by
  unfold row64
  rw [cached_63_11101]
  rfl
private theorem cached_64_111011 : row64 0 1 1 1 0 1 1=[15,9,3,14,1,12] := by
  unfold row64
  rw [cached_63_11101]
  rfl
private theorem cached_64_111100 : row64 0 1 1 1 1 0 0=[15,9,3,14,1,13] := by
  unfold row64
  rw [cached_63_11110]
  rfl
private theorem cached_64_111101 : row64 0 1 1 1 1 0 1=[15,9,3,14,1,14] := by
  unfold row64
  rw [cached_63_11110]
  rfl
private theorem cached_64_111110 : row64 0 1 1 1 1 1 0=[15,9,3,14,1,13] := by
  unfold row64
  rw [cached_63_11111]
  rfl
private theorem cached_64_111111 : row64 0 1 1 1 1 1 1=[15,9,3,14,1,14] := by
  unfold row64
  rw [cached_63_11111]
  rfl
private theorem cells_000000 : ∀ g h : Fin 2, Gate 0 0 0 0 0 0 0 g h := by
  simp only [Gate,row65,cached_64_000000]
  decide +kernel
private theorem cells_000001 : ∀ g h : Fin 2, Gate 0 0 0 0 0 0 1 g h := by
  simp only [Gate,row65,cached_64_000001]
  decide +kernel
private theorem cells_000010 : ∀ g h : Fin 2, Gate 0 0 0 0 0 1 0 g h := by
  simp only [Gate,row65,cached_64_000010]
  decide +kernel
private theorem cells_000011 : ∀ g h : Fin 2, Gate 0 0 0 0 0 1 1 g h := by
  simp only [Gate,row65,cached_64_000011]
  decide +kernel
private theorem cells_000100 : ∀ g h : Fin 2, Gate 0 0 0 0 1 0 0 g h := by
  simp only [Gate,row65,cached_64_000100]
  decide +kernel
private theorem cells_000101 : ∀ g h : Fin 2, Gate 0 0 0 0 1 0 1 g h := by
  simp only [Gate,row65,cached_64_000101]
  decide +kernel
private theorem cells_000110 : ∀ g h : Fin 2, Gate 0 0 0 0 1 1 0 g h := by
  simp only [Gate,row65,cached_64_000110]
  decide +kernel
private theorem cells_000111 : ∀ g h : Fin 2, Gate 0 0 0 0 1 1 1 g h := by
  simp only [Gate,row65,cached_64_000111]
  decide +kernel
private theorem cells_001000 : ∀ g h : Fin 2, Gate 0 0 0 1 0 0 0 g h := by
  simp only [Gate,row65,cached_64_001000]
  decide +kernel
private theorem cells_001001 : ∀ g h : Fin 2, Gate 0 0 0 1 0 0 1 g h := by
  simp only [Gate,row65,cached_64_001001]
  decide +kernel
private theorem cells_001010 : ∀ g h : Fin 2, Gate 0 0 0 1 0 1 0 g h := by
  simp only [Gate,row65,cached_64_001010]
  decide +kernel
private theorem cells_001011 : ∀ g h : Fin 2, Gate 0 0 0 1 0 1 1 g h := by
  simp only [Gate,row65,cached_64_001011]
  decide +kernel
private theorem cells_001100 : ∀ g h : Fin 2, Gate 0 0 0 1 1 0 0 g h := by
  simp only [Gate,row65,cached_64_001100]
  decide +kernel
private theorem cells_001101 : ∀ g h : Fin 2, Gate 0 0 0 1 1 0 1 g h := by
  simp only [Gate,row65,cached_64_001101]
  decide +kernel
private theorem cells_001110 : ∀ g h : Fin 2, Gate 0 0 0 1 1 1 0 g h := by
  simp only [Gate,row65,cached_64_001110]
  decide +kernel
private theorem cells_001111 : ∀ g h : Fin 2, Gate 0 0 0 1 1 1 1 g h := by
  simp only [Gate,row65,cached_64_001111]
  decide +kernel
private theorem cells_010000 : ∀ g h : Fin 2, Gate 0 0 1 0 0 0 0 g h := by
  simp only [Gate,row65,cached_64_010000]
  decide +kernel
private theorem cells_010001 : ∀ g h : Fin 2, Gate 0 0 1 0 0 0 1 g h := by
  simp only [Gate,row65,cached_64_010001]
  decide +kernel
private theorem cells_010010 : ∀ g h : Fin 2, Gate 0 0 1 0 0 1 0 g h := by
  simp only [Gate,row65,cached_64_010010]
  decide +kernel
private theorem cells_010011 : ∀ g h : Fin 2, Gate 0 0 1 0 0 1 1 g h := by
  simp only [Gate,row65,cached_64_010011]
  decide +kernel
private theorem cells_010100 : ∀ g h : Fin 2, Gate 0 0 1 0 1 0 0 g h := by
  simp only [Gate,row65,cached_64_010100]
  decide +kernel
private theorem cells_010101 : ∀ g h : Fin 2, Gate 0 0 1 0 1 0 1 g h := by
  simp only [Gate,row65,cached_64_010101]
  decide +kernel
private theorem cells_010110 : ∀ g h : Fin 2, Gate 0 0 1 0 1 1 0 g h := by
  simp only [Gate,row65,cached_64_010110]
  decide +kernel
private theorem cells_010111 : ∀ g h : Fin 2, Gate 0 0 1 0 1 1 1 g h := by
  simp only [Gate,row65,cached_64_010111]
  decide +kernel
private theorem cells_011000 : ∀ g h : Fin 2, Gate 0 0 1 1 0 0 0 g h := by
  simp only [Gate,row65,cached_64_011000]
  decide +kernel
private theorem cells_011001 : ∀ g h : Fin 2, Gate 0 0 1 1 0 0 1 g h := by
  simp only [Gate,row65,cached_64_011001]
  decide +kernel
private theorem cells_011010 : ∀ g h : Fin 2, Gate 0 0 1 1 0 1 0 g h := by
  simp only [Gate,row65,cached_64_011010]
  decide +kernel
private theorem cells_011011 : ∀ g h : Fin 2, Gate 0 0 1 1 0 1 1 g h := by
  simp only [Gate,row65,cached_64_011011]
  decide +kernel
private theorem cells_011100 : ∀ g h : Fin 2, Gate 0 0 1 1 1 0 0 g h := by
  simp only [Gate,row65,cached_64_011100]
  decide +kernel
private theorem cells_011101 : ∀ g h : Fin 2, Gate 0 0 1 1 1 0 1 g h := by
  simp only [Gate,row65,cached_64_011101]
  decide +kernel
private theorem cells_011110 : ∀ g h : Fin 2, Gate 0 0 1 1 1 1 0 g h := by
  simp only [Gate,row65,cached_64_011110]
  decide +kernel
private theorem cells_011111 : ∀ g h : Fin 2, Gate 0 0 1 1 1 1 1 g h := by
  simp only [Gate,row65,cached_64_011111]
  decide +kernel
private theorem cells_100000 : ∀ g h : Fin 2, Gate 0 1 0 0 0 0 0 g h := by
  simp only [Gate,row65,cached_64_100000]
  decide +kernel
private theorem cells_100001 : ∀ g h : Fin 2, Gate 0 1 0 0 0 0 1 g h := by
  simp only [Gate,row65,cached_64_100001]
  decide +kernel
private theorem cells_100010 : ∀ g h : Fin 2, Gate 0 1 0 0 0 1 0 g h := by
  simp only [Gate,row65,cached_64_100010]
  decide +kernel
private theorem cells_100011 : ∀ g h : Fin 2, Gate 0 1 0 0 0 1 1 g h := by
  simp only [Gate,row65,cached_64_100011]
  decide +kernel
private theorem cells_100100 : ∀ g h : Fin 2, Gate 0 1 0 0 1 0 0 g h := by
  simp only [Gate,row65,cached_64_100100]
  decide +kernel
private theorem cells_100101 : ∀ g h : Fin 2, Gate 0 1 0 0 1 0 1 g h := by
  simp only [Gate,row65,cached_64_100101]
  decide +kernel
private theorem cells_100110 : ∀ g h : Fin 2, Gate 0 1 0 0 1 1 0 g h := by
  simp only [Gate,row65,cached_64_100110]
  decide +kernel
private theorem cells_100111 : ∀ g h : Fin 2, Gate 0 1 0 0 1 1 1 g h := by
  simp only [Gate,row65,cached_64_100111]
  decide +kernel
private theorem cells_101000 : ∀ g h : Fin 2, Gate 0 1 0 1 0 0 0 g h := by
  simp only [Gate,row65,cached_64_101000]
  decide +kernel
private theorem cells_101001 : ∀ g h : Fin 2, Gate 0 1 0 1 0 0 1 g h := by
  simp only [Gate,row65,cached_64_101001]
  decide +kernel
private theorem cells_101010 : ∀ g h : Fin 2, Gate 0 1 0 1 0 1 0 g h := by
  simp only [Gate,row65,cached_64_101010]
  decide +kernel
private theorem cells_101011 : ∀ g h : Fin 2, Gate 0 1 0 1 0 1 1 g h := by
  simp only [Gate,row65,cached_64_101011]
  decide +kernel
private theorem cells_101100 : ∀ g h : Fin 2, Gate 0 1 0 1 1 0 0 g h := by
  simp only [Gate,row65,cached_64_101100]
  decide +kernel
private theorem cells_101101 : ∀ g h : Fin 2, Gate 0 1 0 1 1 0 1 g h := by
  simp only [Gate,row65,cached_64_101101]
  decide +kernel
private theorem cells_101110 : ∀ g h : Fin 2, Gate 0 1 0 1 1 1 0 g h := by
  simp only [Gate,row65,cached_64_101110]
  decide +kernel
private theorem cells_101111 : ∀ g h : Fin 2, Gate 0 1 0 1 1 1 1 g h := by
  simp only [Gate,row65,cached_64_101111]
  decide +kernel
private theorem cells_110000 : ∀ g h : Fin 2, Gate 0 1 1 0 0 0 0 g h := by
  simp only [Gate,row65,cached_64_110000]
  decide +kernel
private theorem cells_110001 : ∀ g h : Fin 2, Gate 0 1 1 0 0 0 1 g h := by
  simp only [Gate,row65,cached_64_110001]
  decide +kernel
private theorem cells_110010 : ∀ g h : Fin 2, Gate 0 1 1 0 0 1 0 g h := by
  simp only [Gate,row65,cached_64_110010]
  decide +kernel
private theorem cells_110011 : ∀ g h : Fin 2, Gate 0 1 1 0 0 1 1 g h := by
  simp only [Gate,row65,cached_64_110011]
  decide +kernel
private theorem cells_110100 : ∀ g h : Fin 2, Gate 0 1 1 0 1 0 0 g h := by
  simp only [Gate,row65,cached_64_110100]
  decide +kernel
private theorem cells_110101 : ∀ g h : Fin 2, Gate 0 1 1 0 1 0 1 g h := by
  simp only [Gate,row65,cached_64_110101]
  decide +kernel
private theorem cells_110110 : ∀ g h : Fin 2, Gate 0 1 1 0 1 1 0 g h := by
  simp only [Gate,row65,cached_64_110110]
  decide +kernel
private theorem cells_110111 : ∀ g h : Fin 2, Gate 0 1 1 0 1 1 1 g h := by
  simp only [Gate,row65,cached_64_110111]
  decide +kernel
private theorem cells_111000 : ∀ g h : Fin 2, Gate 0 1 1 1 0 0 0 g h := by
  simp only [Gate,row65,cached_64_111000]
  decide +kernel
private theorem cells_111001 : ∀ g h : Fin 2, Gate 0 1 1 1 0 0 1 g h := by
  simp only [Gate,row65,cached_64_111001]
  decide +kernel
private theorem cells_111010 : ∀ g h : Fin 2, Gate 0 1 1 1 0 1 0 g h := by
  simp only [Gate,row65,cached_64_111010]
  decide +kernel
private theorem cells_111011 : ∀ g h : Fin 2, Gate 0 1 1 1 0 1 1 g h := by
  simp only [Gate,row65,cached_64_111011]
  decide +kernel
private theorem cells_111100 : ∀ g h : Fin 2, Gate 0 1 1 1 1 0 0 g h := by
  simp only [Gate,row65,cached_64_111100]
  decide +kernel
private theorem cells_111101 : ∀ g h : Fin 2, Gate 0 1 1 1 1 0 1 g h := by
  simp only [Gate,row65,cached_64_111101]
  decide +kernel
private theorem cells_111110 : ∀ g h : Fin 2, Gate 0 1 1 1 1 1 0 g h := by
  simp only [Gate,row65,cached_64_111110]
  decide +kernel
private theorem cells_111111 : ∀ g h : Fin 2, Gate 0 1 1 1 1 1 1 g h := by
  simp only [Gate,row65,cached_64_111111]
  decide +kernel
theorem mode_0 (a b c d e f g h : Fin 2) : Gate 0 a b c d e f g h := by
  rcases cases2 a with rfl | rfl
  all_goals rcases cases2 b with rfl | rfl
  all_goals rcases cases2 c with rfl | rfl
  all_goals rcases cases2 d with rfl | rfl
  all_goals rcases cases2 e with rfl | rfl
  all_goals rcases cases2 f with rfl | rfl
  · exact cells_000000 g h
  · exact cells_000001 g h
  · exact cells_000010 g h
  · exact cells_000011 g h
  · exact cells_000100 g h
  · exact cells_000101 g h
  · exact cells_000110 g h
  · exact cells_000111 g h
  · exact cells_001000 g h
  · exact cells_001001 g h
  · exact cells_001010 g h
  · exact cells_001011 g h
  · exact cells_001100 g h
  · exact cells_001101 g h
  · exact cells_001110 g h
  · exact cells_001111 g h
  · exact cells_010000 g h
  · exact cells_010001 g h
  · exact cells_010010 g h
  · exact cells_010011 g h
  · exact cells_010100 g h
  · exact cells_010101 g h
  · exact cells_010110 g h
  · exact cells_010111 g h
  · exact cells_011000 g h
  · exact cells_011001 g h
  · exact cells_011010 g h
  · exact cells_011011 g h
  · exact cells_011100 g h
  · exact cells_011101 g h
  · exact cells_011110 g h
  · exact cells_011111 g h
  · exact cells_100000 g h
  · exact cells_100001 g h
  · exact cells_100010 g h
  · exact cells_100011 g h
  · exact cells_100100 g h
  · exact cells_100101 g h
  · exact cells_100110 g h
  · exact cells_100111 g h
  · exact cells_101000 g h
  · exact cells_101001 g h
  · exact cells_101010 g h
  · exact cells_101011 g h
  · exact cells_101100 g h
  · exact cells_101101 g h
  · exact cells_101110 g h
  · exact cells_101111 g h
  · exact cells_110000 g h
  · exact cells_110001 g h
  · exact cells_110010 g h
  · exact cells_110011 g h
  · exact cells_110100 g h
  · exact cells_110101 g h
  · exact cells_110110 g h
  · exact cells_110111 g h
  · exact cells_111000 g h
  · exact cells_111001 g h
  · exact cells_111010 g h
  · exact cells_111011 g h
  · exact cells_111100 g h
  · exact cells_111101 g h
  · exact cells_111110 g h
  · exact cells_111111 g h
#print axioms mode_0
end W20ScalarT240.Terminal57NineEqualCarryReturn
