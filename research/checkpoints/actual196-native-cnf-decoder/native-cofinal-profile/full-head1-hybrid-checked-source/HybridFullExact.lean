import HybridFullChecks1
import HybridFullChecks2
import HybridFullChecks3
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridFull_check : ∀ (i : Fin HybridFullCount), hybridFullReachCheck i ∧ hybridFullPredCheck i := by
  intro i
  have hbound : i.val<229 := i.isLt
  by_cases hh0 : i.val<24
  · have hh : i.val-0<24 := by omega
    have he : (⟨(i.val-0)+0,by change (i.val-0)+0<229; omega⟩ : Fin HybridFullCount)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (hybridFull_check_chunk0 ⟨i.val-0,hh⟩)
  ·
    by_cases hh24 : i.val<48
    · have hh : i.val-24<24 := by omega
      have he : (⟨(i.val-24)+24,by change (i.val-24)+24<229; omega⟩ : Fin HybridFullCount)=i := Fin.ext (by change i.val-24+24=i.val; omega)
      simpa only [he] using (hybridFull_check_chunk24 ⟨i.val-24,hh⟩)
    ·
      by_cases hh48 : i.val<72
      · have hh : i.val-48<24 := by omega
        have he : (⟨(i.val-48)+48,by change (i.val-48)+48<229; omega⟩ : Fin HybridFullCount)=i := Fin.ext (by change i.val-48+48=i.val; omega)
        simpa only [he] using (hybridFull_check_chunk48 ⟨i.val-48,hh⟩)
      ·
        by_cases hh72 : i.val<96
        · have hh : i.val-72<24 := by omega
          have he : (⟨(i.val-72)+72,by change (i.val-72)+72<229; omega⟩ : Fin HybridFullCount)=i := Fin.ext (by change i.val-72+72=i.val; omega)
          simpa only [he] using (hybridFull_check_chunk72 ⟨i.val-72,hh⟩)
        ·
          by_cases hh96 : i.val<120
          · have hh : i.val-96<24 := by omega
            have he : (⟨(i.val-96)+96,by change (i.val-96)+96<229; omega⟩ : Fin HybridFullCount)=i := Fin.ext (by change i.val-96+96=i.val; omega)
            simpa only [he] using (hybridFull_check_chunk96 ⟨i.val-96,hh⟩)
          ·
            by_cases hh120 : i.val<144
            · have hh : i.val-120<24 := by omega
              have he : (⟨(i.val-120)+120,by change (i.val-120)+120<229; omega⟩ : Fin HybridFullCount)=i := Fin.ext (by change i.val-120+120=i.val; omega)
              simpa only [he] using (hybridFull_check_chunk120 ⟨i.val-120,hh⟩)
            ·
              by_cases hh144 : i.val<168
              · have hh : i.val-144<24 := by omega
                have he : (⟨(i.val-144)+144,by change (i.val-144)+144<229; omega⟩ : Fin HybridFullCount)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                simpa only [he] using (hybridFull_check_chunk144 ⟨i.val-144,hh⟩)
              ·
                by_cases hh168 : i.val<192
                · have hh : i.val-168<24 := by omega
                  have he : (⟨(i.val-168)+168,by change (i.val-168)+168<229; omega⟩ : Fin HybridFullCount)=i := Fin.ext (by change i.val-168+168=i.val; omega)
                  simpa only [he] using (hybridFull_check_chunk168 ⟨i.val-168,hh⟩)
                ·
                  by_cases hh192 : i.val<216
                  · have hh : i.val-192<24 := by omega
                    have he : (⟨(i.val-192)+192,by change (i.val-192)+192<229; omega⟩ : Fin HybridFullCount)=i := Fin.ext (by change i.val-192+192=i.val; omega)
                    simpa only [he] using (hybridFull_check_chunk192 ⟨i.val-192,hh⟩)
                  ·
                    have hh : i.val-216<13 := by omega
                    have he : (⟨(i.val-216)+216,by change (i.val-216)+216<229; omega⟩ : Fin HybridFullCount)=i := Fin.ext (by change i.val-216+216=i.val; omega)
                    simpa only [he] using (hybridFull_check_chunk216 ⟨i.val-216,hh⟩)
#print axioms hybridFull_check
def hybridFullCert : MixedGraphCert fullProfile fullProfile HybridFullCount where
  pos := by decide
  node := hybridFullNode
  parent := hybridFullParent
  mark := hybridFullMarked
  pred := hybridFullPred
  origin := hybridFull_origin
  reach i := (hybridFull_check i).1
  cofinal i := (hybridFull_check i).2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
