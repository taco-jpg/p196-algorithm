import P196.W20ScalarT240.Terminal57NineEqualCarryData
namespace W20ScalarT240.Terminal57NineEqualCarryReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
private theorem cached_000000 : row64 3 0 0 0 0 0 0=[15,9,7,18,5,7] := by rfl
private theorem cells_000000 : ∀ g h : Fin 2, Gate 3 0 0 0 0 0 0 g h := by
  simp only [Gate,row65,cached_000000]
  decide +kernel
private theorem cached_000001 : row64 3 0 0 0 0 0 1=[15,9,7,18,5,8] := by rfl
private theorem cells_000001 : ∀ g h : Fin 2, Gate 3 0 0 0 0 0 1 g h := by
  simp only [Gate,row65,cached_000001]
  decide +kernel
private theorem cached_000010 : row64 3 0 0 0 0 1 0=[15,9,7,18,5,7] := by rfl
private theorem cells_000010 : ∀ g h : Fin 2, Gate 3 0 0 0 0 1 0 g h := by
  simp only [Gate,row65,cached_000010]
  decide +kernel
private theorem cached_000011 : row64 3 0 0 0 0 1 1=[15,9,7,18,5,8] := by rfl
private theorem cells_000011 : ∀ g h : Fin 2, Gate 3 0 0 0 0 1 1 g h := by
  simp only [Gate,row65,cached_000011]
  decide +kernel
private theorem cached_000100 : row64 3 0 0 0 1 0 0=[15,9,7,18,5,9] := by rfl
private theorem cells_000100 : ∀ g h : Fin 2, Gate 3 0 0 0 1 0 0 g h := by
  simp only [Gate,row65,cached_000100]
  decide +kernel
private theorem cached_000101 : row64 3 0 0 0 1 0 1=[15,9,7,18,5,10] := by rfl
private theorem cells_000101 : ∀ g h : Fin 2, Gate 3 0 0 0 1 0 1 g h := by
  simp only [Gate,row65,cached_000101]
  decide +kernel
private theorem cached_000110 : row64 3 0 0 0 1 1 0=[15,9,7,18,5,9] := by rfl
private theorem cells_000110 : ∀ g h : Fin 2, Gate 3 0 0 0 1 1 0 g h := by
  simp only [Gate,row65,cached_000110]
  decide +kernel
private theorem cached_000111 : row64 3 0 0 0 1 1 1=[15,9,7,18,5,10] := by rfl
private theorem cells_000111 : ∀ g h : Fin 2, Gate 3 0 0 0 1 1 1 g h := by
  simp only [Gate,row65,cached_000111]
  decide +kernel
private theorem cached_001000 : row64 3 0 0 1 0 0 0=[15,9,7,18,5,7] := by rfl
private theorem cells_001000 : ∀ g h : Fin 2, Gate 3 0 0 1 0 0 0 g h := by
  simp only [Gate,row65,cached_001000]
  decide +kernel
private theorem cached_001001 : row64 3 0 0 1 0 0 1=[15,9,7,18,5,8] := by rfl
private theorem cells_001001 : ∀ g h : Fin 2, Gate 3 0 0 1 0 0 1 g h := by
  simp only [Gate,row65,cached_001001]
  decide +kernel
private theorem cached_001010 : row64 3 0 0 1 0 1 0=[15,9,7,18,5,7] := by rfl
private theorem cells_001010 : ∀ g h : Fin 2, Gate 3 0 0 1 0 1 0 g h := by
  simp only [Gate,row65,cached_001010]
  decide +kernel
private theorem cached_001011 : row64 3 0 0 1 0 1 1=[15,9,7,18,5,8] := by rfl
private theorem cells_001011 : ∀ g h : Fin 2, Gate 3 0 0 1 0 1 1 g h := by
  simp only [Gate,row65,cached_001011]
  decide +kernel
private theorem cached_001100 : row64 3 0 0 1 1 0 0=[15,9,7,18,5,9] := by rfl
private theorem cells_001100 : ∀ g h : Fin 2, Gate 3 0 0 1 1 0 0 g h := by
  simp only [Gate,row65,cached_001100]
  decide +kernel
private theorem cached_001101 : row64 3 0 0 1 1 0 1=[15,9,7,18,5,10] := by rfl
private theorem cells_001101 : ∀ g h : Fin 2, Gate 3 0 0 1 1 0 1 g h := by
  simp only [Gate,row65,cached_001101]
  decide +kernel
private theorem cached_001110 : row64 3 0 0 1 1 1 0=[15,9,7,18,5,9] := by rfl
private theorem cells_001110 : ∀ g h : Fin 2, Gate 3 0 0 1 1 1 0 g h := by
  simp only [Gate,row65,cached_001110]
  decide +kernel
private theorem cached_001111 : row64 3 0 0 1 1 1 1=[15,9,7,18,5,10] := by rfl
private theorem cells_001111 : ∀ g h : Fin 2, Gate 3 0 0 1 1 1 1 g h := by
  simp only [Gate,row65,cached_001111]
  decide +kernel
private theorem cached_010000 : row64 3 0 1 0 0 0 0=[15,9,7,18,5,11] := by rfl
private theorem cells_010000 : ∀ g h : Fin 2, Gate 3 0 1 0 0 0 0 g h := by
  simp only [Gate,row65,cached_010000]
  decide +kernel
private theorem cached_010001 : row64 3 0 1 0 0 0 1=[15,9,7,18,5,12] := by rfl
private theorem cells_010001 : ∀ g h : Fin 2, Gate 3 0 1 0 0 0 1 g h := by
  simp only [Gate,row65,cached_010001]
  decide +kernel
private theorem cached_010010 : row64 3 0 1 0 0 1 0=[15,9,7,18,5,11] := by rfl
private theorem cells_010010 : ∀ g h : Fin 2, Gate 3 0 1 0 0 1 0 g h := by
  simp only [Gate,row65,cached_010010]
  decide +kernel
private theorem cached_010011 : row64 3 0 1 0 0 1 1=[15,9,7,18,5,12] := by rfl
private theorem cells_010011 : ∀ g h : Fin 2, Gate 3 0 1 0 0 1 1 g h := by
  simp only [Gate,row65,cached_010011]
  decide +kernel
private theorem cached_010100 : row64 3 0 1 0 1 0 0=[15,9,7,18,5,13] := by rfl
private theorem cells_010100 : ∀ g h : Fin 2, Gate 3 0 1 0 1 0 0 g h := by
  simp only [Gate,row65,cached_010100]
  decide +kernel
private theorem cached_010101 : row64 3 0 1 0 1 0 1=[15,9,7,18,5,14] := by rfl
private theorem cells_010101 : ∀ g h : Fin 2, Gate 3 0 1 0 1 0 1 g h := by
  simp only [Gate,row65,cached_010101]
  decide +kernel
private theorem cached_010110 : row64 3 0 1 0 1 1 0=[15,9,7,18,5,13] := by rfl
private theorem cells_010110 : ∀ g h : Fin 2, Gate 3 0 1 0 1 1 0 g h := by
  simp only [Gate,row65,cached_010110]
  decide +kernel
private theorem cached_010111 : row64 3 0 1 0 1 1 1=[15,9,7,18,5,14] := by rfl
private theorem cells_010111 : ∀ g h : Fin 2, Gate 3 0 1 0 1 1 1 g h := by
  simp only [Gate,row65,cached_010111]
  decide +kernel
private theorem cached_011000 : row64 3 0 1 1 0 0 0=[15,9,7,18,5,11] := by rfl
private theorem cells_011000 : ∀ g h : Fin 2, Gate 3 0 1 1 0 0 0 g h := by
  simp only [Gate,row65,cached_011000]
  decide +kernel
private theorem cached_011001 : row64 3 0 1 1 0 0 1=[15,9,7,18,5,12] := by rfl
private theorem cells_011001 : ∀ g h : Fin 2, Gate 3 0 1 1 0 0 1 g h := by
  simp only [Gate,row65,cached_011001]
  decide +kernel
private theorem cached_011010 : row64 3 0 1 1 0 1 0=[15,9,7,18,5,11] := by rfl
private theorem cells_011010 : ∀ g h : Fin 2, Gate 3 0 1 1 0 1 0 g h := by
  simp only [Gate,row65,cached_011010]
  decide +kernel
private theorem cached_011011 : row64 3 0 1 1 0 1 1=[15,9,7,18,5,12] := by rfl
private theorem cells_011011 : ∀ g h : Fin 2, Gate 3 0 1 1 0 1 1 g h := by
  simp only [Gate,row65,cached_011011]
  decide +kernel
private theorem cached_011100 : row64 3 0 1 1 1 0 0=[15,9,7,18,5,13] := by rfl
private theorem cells_011100 : ∀ g h : Fin 2, Gate 3 0 1 1 1 0 0 g h := by
  simp only [Gate,row65,cached_011100]
  decide +kernel
private theorem cached_011101 : row64 3 0 1 1 1 0 1=[15,9,7,18,5,14] := by rfl
private theorem cells_011101 : ∀ g h : Fin 2, Gate 3 0 1 1 1 0 1 g h := by
  simp only [Gate,row65,cached_011101]
  decide +kernel
private theorem cached_011110 : row64 3 0 1 1 1 1 0=[15,9,7,18,5,13] := by rfl
private theorem cells_011110 : ∀ g h : Fin 2, Gate 3 0 1 1 1 1 0 g h := by
  simp only [Gate,row65,cached_011110]
  decide +kernel
private theorem cached_011111 : row64 3 0 1 1 1 1 1=[15,9,7,18,5,14] := by rfl
private theorem cells_011111 : ∀ g h : Fin 2, Gate 3 0 1 1 1 1 1 g h := by
  simp only [Gate,row65,cached_011111]
  decide +kernel
private theorem cached_100000 : row64 3 1 0 0 0 0 0=[15,9,7,18,5,7] := by rfl
private theorem cells_100000 : ∀ g h : Fin 2, Gate 3 1 0 0 0 0 0 g h := by
  simp only [Gate,row65,cached_100000]
  decide +kernel
private theorem cached_100001 : row64 3 1 0 0 0 0 1=[15,9,7,18,5,8] := by rfl
private theorem cells_100001 : ∀ g h : Fin 2, Gate 3 1 0 0 0 0 1 g h := by
  simp only [Gate,row65,cached_100001]
  decide +kernel
private theorem cached_100010 : row64 3 1 0 0 0 1 0=[15,9,7,18,5,7] := by rfl
private theorem cells_100010 : ∀ g h : Fin 2, Gate 3 1 0 0 0 1 0 g h := by
  simp only [Gate,row65,cached_100010]
  decide +kernel
private theorem cached_100011 : row64 3 1 0 0 0 1 1=[15,9,7,18,5,8] := by rfl
private theorem cells_100011 : ∀ g h : Fin 2, Gate 3 1 0 0 0 1 1 g h := by
  simp only [Gate,row65,cached_100011]
  decide +kernel
private theorem cached_100100 : row64 3 1 0 0 1 0 0=[15,9,7,18,5,9] := by rfl
private theorem cells_100100 : ∀ g h : Fin 2, Gate 3 1 0 0 1 0 0 g h := by
  simp only [Gate,row65,cached_100100]
  decide +kernel
private theorem cached_100101 : row64 3 1 0 0 1 0 1=[15,9,7,18,5,10] := by rfl
private theorem cells_100101 : ∀ g h : Fin 2, Gate 3 1 0 0 1 0 1 g h := by
  simp only [Gate,row65,cached_100101]
  decide +kernel
private theorem cached_100110 : row64 3 1 0 0 1 1 0=[15,9,7,18,5,9] := by rfl
private theorem cells_100110 : ∀ g h : Fin 2, Gate 3 1 0 0 1 1 0 g h := by
  simp only [Gate,row65,cached_100110]
  decide +kernel
private theorem cached_100111 : row64 3 1 0 0 1 1 1=[15,9,7,18,5,10] := by rfl
private theorem cells_100111 : ∀ g h : Fin 2, Gate 3 1 0 0 1 1 1 g h := by
  simp only [Gate,row65,cached_100111]
  decide +kernel
private theorem cached_101000 : row64 3 1 0 1 0 0 0=[15,9,7,18,5,7] := by rfl
private theorem cells_101000 : ∀ g h : Fin 2, Gate 3 1 0 1 0 0 0 g h := by
  simp only [Gate,row65,cached_101000]
  decide +kernel
private theorem cached_101001 : row64 3 1 0 1 0 0 1=[15,9,7,18,5,8] := by rfl
private theorem cells_101001 : ∀ g h : Fin 2, Gate 3 1 0 1 0 0 1 g h := by
  simp only [Gate,row65,cached_101001]
  decide +kernel
private theorem cached_101010 : row64 3 1 0 1 0 1 0=[15,9,7,18,5,7] := by rfl
private theorem cells_101010 : ∀ g h : Fin 2, Gate 3 1 0 1 0 1 0 g h := by
  simp only [Gate,row65,cached_101010]
  decide +kernel
private theorem cached_101011 : row64 3 1 0 1 0 1 1=[15,9,7,18,5,8] := by rfl
private theorem cells_101011 : ∀ g h : Fin 2, Gate 3 1 0 1 0 1 1 g h := by
  simp only [Gate,row65,cached_101011]
  decide +kernel
private theorem cached_101100 : row64 3 1 0 1 1 0 0=[15,9,7,18,5,9] := by rfl
private theorem cells_101100 : ∀ g h : Fin 2, Gate 3 1 0 1 1 0 0 g h := by
  simp only [Gate,row65,cached_101100]
  decide +kernel
private theorem cached_101101 : row64 3 1 0 1 1 0 1=[15,9,7,18,5,10] := by rfl
private theorem cells_101101 : ∀ g h : Fin 2, Gate 3 1 0 1 1 0 1 g h := by
  simp only [Gate,row65,cached_101101]
  decide +kernel
private theorem cached_101110 : row64 3 1 0 1 1 1 0=[15,9,7,18,5,9] := by rfl
private theorem cells_101110 : ∀ g h : Fin 2, Gate 3 1 0 1 1 1 0 g h := by
  simp only [Gate,row65,cached_101110]
  decide +kernel
private theorem cached_101111 : row64 3 1 0 1 1 1 1=[15,9,7,18,5,10] := by rfl
private theorem cells_101111 : ∀ g h : Fin 2, Gate 3 1 0 1 1 1 1 g h := by
  simp only [Gate,row65,cached_101111]
  decide +kernel
private theorem cached_110000 : row64 3 1 1 0 0 0 0=[15,9,7,18,5,11] := by rfl
private theorem cells_110000 : ∀ g h : Fin 2, Gate 3 1 1 0 0 0 0 g h := by
  simp only [Gate,row65,cached_110000]
  decide +kernel
private theorem cached_110001 : row64 3 1 1 0 0 0 1=[15,9,7,18,5,12] := by rfl
private theorem cells_110001 : ∀ g h : Fin 2, Gate 3 1 1 0 0 0 1 g h := by
  simp only [Gate,row65,cached_110001]
  decide +kernel
private theorem cached_110010 : row64 3 1 1 0 0 1 0=[15,9,7,18,5,11] := by rfl
private theorem cells_110010 : ∀ g h : Fin 2, Gate 3 1 1 0 0 1 0 g h := by
  simp only [Gate,row65,cached_110010]
  decide +kernel
private theorem cached_110011 : row64 3 1 1 0 0 1 1=[15,9,7,18,5,12] := by rfl
private theorem cells_110011 : ∀ g h : Fin 2, Gate 3 1 1 0 0 1 1 g h := by
  simp only [Gate,row65,cached_110011]
  decide +kernel
private theorem cached_110100 : row64 3 1 1 0 1 0 0=[15,9,7,18,5,13] := by rfl
private theorem cells_110100 : ∀ g h : Fin 2, Gate 3 1 1 0 1 0 0 g h := by
  simp only [Gate,row65,cached_110100]
  decide +kernel
private theorem cached_110101 : row64 3 1 1 0 1 0 1=[15,9,7,18,5,14] := by rfl
private theorem cells_110101 : ∀ g h : Fin 2, Gate 3 1 1 0 1 0 1 g h := by
  simp only [Gate,row65,cached_110101]
  decide +kernel
private theorem cached_110110 : row64 3 1 1 0 1 1 0=[15,9,7,18,5,13] := by rfl
private theorem cells_110110 : ∀ g h : Fin 2, Gate 3 1 1 0 1 1 0 g h := by
  simp only [Gate,row65,cached_110110]
  decide +kernel
private theorem cached_110111 : row64 3 1 1 0 1 1 1=[15,9,7,18,5,14] := by rfl
private theorem cells_110111 : ∀ g h : Fin 2, Gate 3 1 1 0 1 1 1 g h := by
  simp only [Gate,row65,cached_110111]
  decide +kernel
private theorem cached_111000 : row64 3 1 1 1 0 0 0=[15,9,7,18,5,11] := by rfl
private theorem cells_111000 : ∀ g h : Fin 2, Gate 3 1 1 1 0 0 0 g h := by
  simp only [Gate,row65,cached_111000]
  decide +kernel
private theorem cached_111001 : row64 3 1 1 1 0 0 1=[15,9,7,18,5,12] := by rfl
private theorem cells_111001 : ∀ g h : Fin 2, Gate 3 1 1 1 0 0 1 g h := by
  simp only [Gate,row65,cached_111001]
  decide +kernel
private theorem cached_111010 : row64 3 1 1 1 0 1 0=[15,9,7,18,5,11] := by rfl
private theorem cells_111010 : ∀ g h : Fin 2, Gate 3 1 1 1 0 1 0 g h := by
  simp only [Gate,row65,cached_111010]
  decide +kernel
private theorem cached_111011 : row64 3 1 1 1 0 1 1=[15,9,7,18,5,12] := by rfl
private theorem cells_111011 : ∀ g h : Fin 2, Gate 3 1 1 1 0 1 1 g h := by
  simp only [Gate,row65,cached_111011]
  decide +kernel
private theorem cached_111100 : row64 3 1 1 1 1 0 0=[15,9,7,18,5,13] := by rfl
private theorem cells_111100 : ∀ g h : Fin 2, Gate 3 1 1 1 1 0 0 g h := by
  simp only [Gate,row65,cached_111100]
  decide +kernel
private theorem cached_111101 : row64 3 1 1 1 1 0 1=[15,9,7,18,5,14] := by rfl
private theorem cells_111101 : ∀ g h : Fin 2, Gate 3 1 1 1 1 0 1 g h := by
  simp only [Gate,row65,cached_111101]
  decide +kernel
private theorem cached_111110 : row64 3 1 1 1 1 1 0=[15,9,7,18,5,13] := by rfl
private theorem cells_111110 : ∀ g h : Fin 2, Gate 3 1 1 1 1 1 0 g h := by
  simp only [Gate,row65,cached_111110]
  decide +kernel
private theorem cached_111111 : row64 3 1 1 1 1 1 1=[15,9,7,18,5,14] := by rfl
private theorem cells_111111 : ∀ g h : Fin 2, Gate 3 1 1 1 1 1 1 g h := by
  simp only [Gate,row65,cached_111111]
  decide +kernel
theorem mode_3 (a b c d e f g h : Fin 2) : Gate 3 a b c d e f g h := by
  rcases cases2 a with rfl | rfl
  all_goals rcases cases2 b with rfl | rfl
  all_goals rcases cases2 c with rfl | rfl
  all_goals rcases cases2 d with rfl | rfl
  all_goals rcases cases2 e with rfl | rfl
  all_goals rcases cases2 f with rfl | rfl
  all_goals first
    | exact cells_000000 g h
    | exact cells_000001 g h
    | exact cells_000010 g h
    | exact cells_000011 g h
    | exact cells_000100 g h
    | exact cells_000101 g h
    | exact cells_000110 g h
    | exact cells_000111 g h
    | exact cells_001000 g h
    | exact cells_001001 g h
    | exact cells_001010 g h
    | exact cells_001011 g h
    | exact cells_001100 g h
    | exact cells_001101 g h
    | exact cells_001110 g h
    | exact cells_001111 g h
    | exact cells_010000 g h
    | exact cells_010001 g h
    | exact cells_010010 g h
    | exact cells_010011 g h
    | exact cells_010100 g h
    | exact cells_010101 g h
    | exact cells_010110 g h
    | exact cells_010111 g h
    | exact cells_011000 g h
    | exact cells_011001 g h
    | exact cells_011010 g h
    | exact cells_011011 g h
    | exact cells_011100 g h
    | exact cells_011101 g h
    | exact cells_011110 g h
    | exact cells_011111 g h
    | exact cells_100000 g h
    | exact cells_100001 g h
    | exact cells_100010 g h
    | exact cells_100011 g h
    | exact cells_100100 g h
    | exact cells_100101 g h
    | exact cells_100110 g h
    | exact cells_100111 g h
    | exact cells_101000 g h
    | exact cells_101001 g h
    | exact cells_101010 g h
    | exact cells_101011 g h
    | exact cells_101100 g h
    | exact cells_101101 g h
    | exact cells_101110 g h
    | exact cells_101111 g h
    | exact cells_110000 g h
    | exact cells_110001 g h
    | exact cells_110010 g h
    | exact cells_110011 g h
    | exact cells_110100 g h
    | exact cells_110101 g h
    | exact cells_110110 g h
    | exact cells_110111 g h
    | exact cells_111000 g h
    | exact cells_111001 g h
    | exact cells_111010 g h
    | exact cells_111011 g h
    | exact cells_111100 g h
    | exact cells_111101 g h
    | exact cells_111110 g h
    | exact cells_111111 g h
#print axioms mode_3
end W20ScalarT240.Terminal57NineEqualCarryReturn
