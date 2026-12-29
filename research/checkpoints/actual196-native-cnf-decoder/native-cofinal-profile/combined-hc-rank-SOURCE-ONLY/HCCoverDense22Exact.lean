import HCCoverDense22Part1
import HCCoverDense22Part2
import HCCoverDense22Part3
import HCCoverDense22Part4
import HCCoverDense22Part5
import HCCoverDense22Part6
import HCCoverDense22Part7
import HCCoverDense22Part8
import HCCoverDense22Part9
import HCCoverDense22Part10
import HCCoverDense22Part11
import HCCoverDense22Part12
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hc_cover_chunk22 : ∀ (a : Fin 1), let i : Fin 223 := ⟨a.val+22,by have := a.isLt; omega⟩; hcOldCoverCheck i=true := by
  intro a
  have ha : a=0 := Fin.ext (by have := a.isLt; omega)
  subst a
  change hcOldCoverCheck 22=true
  unfold hcOldCoverCheck
  have he : fullFiber 22=[12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] := by decide +kernel
  rw [he]
  simp only [List.all_cons,List.all_nil,hc_cover_dense22_head12,hc_cover_dense22_head13,hc_cover_dense22_head14,hc_cover_dense22_head15,hc_cover_dense22_head16,hc_cover_dense22_head17,hc_cover_dense22_head18,hc_cover_dense22_head19,hc_cover_dense22_head20,hc_cover_dense22_head21,hc_cover_dense22_head22,hc_cover_dense22_head23,hc_cover_dense22_head24,hc_cover_dense22_head25,hc_cover_dense22_head26,hc_cover_dense22_head27,hc_cover_dense22_head28,Bool.true_and]
#print axioms hc_cover_chunk22
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
