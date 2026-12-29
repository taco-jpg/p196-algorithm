import HCCoverDense6Part1
import HCCoverDense6Part2
import HCCoverDense6Part3
import HCCoverDense6Part4
import HCCoverDense6Part5
import HCCoverDense6Part6
import HCCoverDense6Part7
import HCCoverDense6Part8
import HCCoverDense6Part9
import HCCoverDense6Part10
import HCCoverDense6Part11
import HCCoverDense6Part12
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hc_cover_chunk6 : ∀ (a : Fin 1), let i : Fin 223 := ⟨a.val+6,by have := a.isLt; omega⟩; hcOldCoverCheck i=true := by
  intro a
  have ha : a=0 := Fin.ext (by have := a.isLt; omega)
  subst a
  change hcOldCoverCheck 6=true
  unfold hcOldCoverCheck
  have he : fullFiber 6=[6,7,9,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] := by decide +kernel
  rw [he]
  simp only [List.all_cons,List.all_nil,hc_cover_dense6_head6,hc_cover_dense6_head7,hc_cover_dense6_head9,hc_cover_dense6_head12,hc_cover_dense6_head13,hc_cover_dense6_head14,hc_cover_dense6_head15,hc_cover_dense6_head16,hc_cover_dense6_head17,hc_cover_dense6_head18,hc_cover_dense6_head19,hc_cover_dense6_head20,hc_cover_dense6_head21,hc_cover_dense6_head22,hc_cover_dense6_head23,hc_cover_dense6_head24,hc_cover_dense6_head25,hc_cover_dense6_head26,hc_cover_dense6_head27,hc_cover_dense6_head28,Bool.true_and]
#print axioms hc_cover_chunk6
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
