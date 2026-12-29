import HCHeadSingletonCheck
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
def gcSingletonPath8 : Nat → List Word
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => [⟨[17],some 0⟩,⟨[8,8],none⟩]
  | 7 => [⟨[17],some 4⟩,⟨[8,12],none⟩,⟨[17,5],none⟩,⟨[8,13],some 10⟩,⟨[17,7],some 2⟩,⟨[8,15,9],none⟩,⟨[17,11,0],none⟩,⟨[8,10,2],some 0⟩,⟨[17,0,5],some 0⟩,⟨[8,8,5,5],none⟩]
  | 8 => [⟨[17],some 8⟩,⟨[8,16],none⟩,⟨[17,13],none⟩,⟨[8,12],some 8⟩,⟨[17,4],some 18⟩,⟨[8,12,13],none⟩,⟨[17,5,8],none⟩,⟨[8,13,13],some 16⟩,⟨[17,7,8],some 14⟩,⟨[8,15,15,13],none⟩,⟨[17,11,12,8],none⟩,⟨[8,10,5,11],some 16⟩,⟨[17,0,12,3],some 14⟩,⟨[8,8,3,6,8],none⟩]
  | 9 => [⟨[17],some 12⟩,⟨[8,11],none⟩,⟨[17,3],none⟩,⟨[8,11],some 6⟩,⟨[17,2],some 14⟩,⟨[8,10,7],none⟩,⟨[17,0,15],none⟩,⟨[8,8,6],some 12⟩,⟨[16,16,13],some 4⟩,⟨[7,14,11,8],none⟩,⟨[15,9,3,17],none⟩,⟨[6,5,13,11],some 16⟩,⟨[12,11,7,4],some 14⟩,⟨[3,5,9,11,9],none⟩,⟨[6,11,9,3,0],none⟩,⟨[13,2,9,7,0],none⟩,⟨[4,6,11,16,7],some 0⟩,⟨[8,13,3,13,15],some 0⟩,⟨[17,6,8,7,11],some 2⟩,⟨[8,14,14,15,9,4],none⟩,⟨[17,9,10,11,9,9],none⟩,⟨[8,8,1,3,2,0],some 0⟩]
  | 10 => [⟨[17],some 16⟩,⟨[8,15],none⟩,⟨[17,11],none⟩,⟨[8,10],some 4⟩,⟨[17,0],some 10⟩,⟨[8,8,1],none⟩]
  | _ => []
theorem gcSingletonChecked8 : ∀ z : Fin 11,
    headLitPathCheck ⟨[8],slotCenter z.val⟩ (gcSingletonPath8 z.val)=true := by decide +kernel
#print axioms gcSingletonPath8
#print axioms gcSingletonChecked8
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
