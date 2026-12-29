import Head12Layer3RowData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

theorem exact3_chunk60 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+60,by have := a.isLt; omega⟩
    rawRows3 (rawStep3 i q.val) = nextSet min2 (rawRows3 i) q.val := by decide +kernel
theorem exact3_chunk72 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+72,by have := a.isLt; omega⟩
    rawRows3 (rawStep3 i q.val) = nextSet min2 (rawRows3 i) q.val := by decide +kernel
theorem exact3_chunk84 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+84,by have := a.isLt; omega⟩
    rawRows3 (rawStep3 i q.val) = nextSet min2 (rawRows3 i) q.val := by decide +kernel
theorem exact3_chunk96 : ∀ (a : Fin 5) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+96,by have := a.isLt; omega⟩
    rawRows3 (rawStep3 i q.val) = nextSet min2 (rawRows3 i) q.val := by decide +kernel
theorem exact3 : ∀ (i : Fin 101) (q : Fin 19), rawRows3 (rawStep3 i q.val) = nextSet min2 (rawRows3 i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<12
  · have hh : i.val-0<12 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (exact3_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh12 : i.val<24
    · have hh : i.val-12<12 := by omega
      have he : (⟨(i.val-12)+12,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-12+12=i.val; omega)
      simpa only [he] using (exact3_chunk12 ⟨i.val-12,hh⟩ q)
    ·
      by_cases hh24 : i.val<36
      · have hh : i.val-24<12 := by omega
        have he : (⟨(i.val-24)+24,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-24+24=i.val; omega)
        simpa only [he] using (exact3_chunk24 ⟨i.val-24,hh⟩ q)
      ·
        by_cases hh36 : i.val<48
        · have hh : i.val-36<12 := by omega
          have he : (⟨(i.val-36)+36,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-36+36=i.val; omega)
          simpa only [he] using (exact3_chunk36 ⟨i.val-36,hh⟩ q)
        ·
          by_cases hh48 : i.val<60
          · have hh : i.val-48<12 := by omega
            have he : (⟨(i.val-48)+48,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-48+48=i.val; omega)
            simpa only [he] using (exact3_chunk48 ⟨i.val-48,hh⟩ q)
          ·
            by_cases hh60 : i.val<72
            · have hh : i.val-60<12 := by omega
              have he : (⟨(i.val-60)+60,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-60+60=i.val; omega)
              simpa only [he] using (exact3_chunk60 ⟨i.val-60,hh⟩ q)
            ·
              by_cases hh72 : i.val<84
              · have hh : i.val-72<12 := by omega
                have he : (⟨(i.val-72)+72,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-72+72=i.val; omega)
                simpa only [he] using (exact3_chunk72 ⟨i.val-72,hh⟩ q)
              ·
                by_cases hh84 : i.val<96
                · have hh : i.val-84<12 := by omega
                  have he : (⟨(i.val-84)+84,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-84+84=i.val; omega)
                  simpa only [he] using (exact3_chunk84 ⟨i.val-84,hh⟩ q)
                ·
                  have hh : i.val-96<5 := by omega
                  have he : (⟨(i.val-96)+96,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-96+96=i.val; omega)
                  simpa only [he] using (exact3_chunk96 ⟨i.val-96,hh⟩ q)
def cert3 : TableCert min2 101 := tableOfArrays min2 (by decide) rawRows3 rawStep3 1
  init3 empty3 exact3 (fun i q h => by simp [rawStep3,arrStep,h])
def raw3 : DFA 101 := filter min2 cert3
#print axioms exact3
#print axioms exact3_chunk60
#print axioms exact3_chunk72
#print axioms exact3_chunk84
#print axioms exact3_chunk96
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
