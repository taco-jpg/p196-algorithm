import Head12Layer3MapData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

theorem map3_final_chunk0 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 101 := ⟨a.val+0,by have := a.isLt; omega⟩
    raw3.final i (slotCenter q.val) = min3.final (map3 i) (slotCenter q.val) := by decide +kernel
theorem map3_final_chunk12 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 101 := ⟨a.val+12,by have := a.isLt; omega⟩
    raw3.final i (slotCenter q.val) = min3.final (map3 i) (slotCenter q.val) := by decide +kernel
theorem map3_final_chunk24 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 101 := ⟨a.val+24,by have := a.isLt; omega⟩
    raw3.final i (slotCenter q.val) = min3.final (map3 i) (slotCenter q.val) := by decide +kernel
theorem map3_final_chunk36 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 101 := ⟨a.val+36,by have := a.isLt; omega⟩
    raw3.final i (slotCenter q.val) = min3.final (map3 i) (slotCenter q.val) := by decide +kernel
theorem map3_final_chunk48 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 101 := ⟨a.val+48,by have := a.isLt; omega⟩
    raw3.final i (slotCenter q.val) = min3.final (map3 i) (slotCenter q.val) := by decide +kernel
theorem map3_final_chunk60 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 101 := ⟨a.val+60,by have := a.isLt; omega⟩
    raw3.final i (slotCenter q.val) = min3.final (map3 i) (slotCenter q.val) := by decide +kernel
theorem map3_final_chunk72 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 101 := ⟨a.val+72,by have := a.isLt; omega⟩
    raw3.final i (slotCenter q.val) = min3.final (map3 i) (slotCenter q.val) := by decide +kernel
theorem map3_final_chunk84 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 101 := ⟨a.val+84,by have := a.isLt; omega⟩
    raw3.final i (slotCenter q.val) = min3.final (map3 i) (slotCenter q.val) := by decide +kernel
theorem map3_final_chunk96 : ∀ (a : Fin 5) (q : Fin 11),
    let i : Fin 101 := ⟨a.val+96,by have := a.isLt; omega⟩
    raw3.final i (slotCenter q.val) = min3.final (map3 i) (slotCenter q.val) := by decide +kernel
theorem map3_final : ∀ (i : Fin 101) (q : Fin 11), raw3.final i (slotCenter q.val) = min3.final (map3 i) (slotCenter q.val) := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<12
  · have hh : i.val-0<12 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (map3_final_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh12 : i.val<24
    · have hh : i.val-12<12 := by omega
      have he : (⟨(i.val-12)+12,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-12+12=i.val; omega)
      simpa only [he] using (map3_final_chunk12 ⟨i.val-12,hh⟩ q)
    ·
      by_cases hh24 : i.val<36
      · have hh : i.val-24<12 := by omega
        have he : (⟨(i.val-24)+24,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-24+24=i.val; omega)
        simpa only [he] using (map3_final_chunk24 ⟨i.val-24,hh⟩ q)
      ·
        by_cases hh36 : i.val<48
        · have hh : i.val-36<12 := by omega
          have he : (⟨(i.val-36)+36,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-36+36=i.val; omega)
          simpa only [he] using (map3_final_chunk36 ⟨i.val-36,hh⟩ q)
        ·
          by_cases hh48 : i.val<60
          · have hh : i.val-48<12 := by omega
            have he : (⟨(i.val-48)+48,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-48+48=i.val; omega)
            simpa only [he] using (map3_final_chunk48 ⟨i.val-48,hh⟩ q)
          ·
            by_cases hh60 : i.val<72
            · have hh : i.val-60<12 := by omega
              have he : (⟨(i.val-60)+60,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-60+60=i.val; omega)
              simpa only [he] using (map3_final_chunk60 ⟨i.val-60,hh⟩ q)
            ·
              by_cases hh72 : i.val<84
              · have hh : i.val-72<12 := by omega
                have he : (⟨(i.val-72)+72,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-72+72=i.val; omega)
                simpa only [he] using (map3_final_chunk72 ⟨i.val-72,hh⟩ q)
              ·
                by_cases hh84 : i.val<96
                · have hh : i.val-84<12 := by omega
                  have he : (⟨(i.val-84)+84,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-84+84=i.val; omega)
                  simpa only [he] using (map3_final_chunk84 ⟨i.val-84,hh⟩ q)
                ·
                  have hh : i.val-96<5 := by omega
                  have he : (⟨(i.val-96)+96,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-96+96=i.val; omega)
                  simpa only [he] using (map3_final_chunk96 ⟨i.val-96,hh⟩ q)
def quotient3 : SelectorQuotient raw3 min3 :=
  quotientOfTables min2 cert3 min3 map3 map3_init map3_step
    (fun a q h => by
      change map3 (rawStep3 a q) = arrStep (by decide : 0<55) minTr3 1 (map3 a) q
      simp [rawStep3,arrStep,h,map3_empty]) map3_final
    (fun a c h => by change arrFinal minFinal3 a c = true; simp [arrFinal,h])
theorem selector3_exact (w : Word) : min3.accepts w ↔ ∀ v, Link w v → min2.accepts v :=
  quotient_filter_exact min2 cert3 min3 quotient3 w
#print axioms map3_final
#print axioms selector3_exact
#print axioms map3_final_chunk0
#print axioms map3_final_chunk12
#print axioms map3_final_chunk24
#print axioms map3_final_chunk36
#print axioms map3_final_chunk48
#print axioms map3_final_chunk60
#print axioms map3_final_chunk72
#print axioms map3_final_chunk84
#print axioms map3_final_chunk96
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
