import Head12Layer3Rows
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

def minTr3 : Array (Array Nat) := #[
#[1,2,1,1,1,1,1,3,1,1,1,1,4,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,1,5,5,6,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,7,5,8,1,1,9,5,10,1,1],
#[5,11,1,1,1,1,1,1,1,5,11,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],
#[5,5,5,5,12,5,13,1,1,6,1,1,1,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,7,5,5,5,5,5,5,5,5,5],
#[5,5,5,5,5,5,5,5,5,5,5,5,14,1,9,5,5,15,1],
#[1,1,1,1,1,1,1,1,1,9,5,5,5,5,5,5,5,5,5],
#[5,5,16,1,5,5,5,17,1,18,1,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,19,5,5,5,5,5,5,5,5,20,5],
#[5,5,5,5,21,5,5,22,1,7,5,5,5,5,5,5,5,5,5],
#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,23,1],
#[5,5,5,5,5,5,5,5,5,5,5,24,1,1,9,25,1,1,1],
#[5,26,1,1,5,27,1,1,1,18,1,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,5,28,5,8,1,1,1,5,10,1,1],
#[5,29,1,1,7,5,30,1,1,1,1,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,5,18,1,1,1,1,1,1,1,1,1],
#[5,11,5,5,5,5,31,1,1,1,11,5,5,5,5,32,1,1,1],
#[5,11,5,5,5,5,31,1,1,5,11,5,5,5,5,32,1,1,1],
#[5,5,5,5,5,5,5,5,5,21,5,5,5,5,33,5,5,34,1],
#[5,5,5,5,5,5,5,35,1,1,1,1,1,1,1,1,1,1,1],
#[5,36,1,1,35,1,1,1,1,23,1,1,1,1,1,1,1,1,1],
#[5,5,16,1,7,5,5,17,1,1,1,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,5,5,5,5,14,1,5,5,5,15,1],
#[5,5,5,37,1,5,5,38,1,1,1,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,5,5,5,5,5,39,9,5,5,40,1],
#[5,5,5,5,5,5,5,5,5,28,1,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,5,28,5,5,5,39,1,5,5,40,1],
#[5,5,5,37,7,5,5,38,1,1,1,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,41,1,5,5,5,5,5,5,5,41,1],
#[5,5,5,5,5,5,5,5,41,5,5,5,5,5,5,5,5,41,1],
#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,42,5,43,1,1],
#[5,5,5,5,5,5,44,1,1,18,1,1,1,1,1,1,1,1,1],
#[5,5,45,1,46,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,5,28,5,5,6,1,1,1,1,1,1],
#[5,29,1,1,1,5,30,1,1,1,1,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,5,5,5,8,1,1,9,5,10,1,1],
#[5,26,1,1,7,27,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,5,5,5,24,1,1,5,25,1,1,1],
#[1,47,1,1,1,1,1,1,1,1,48,1,1,1,1,1,1,1,1],
#[5,5,5,5,12,5,13,1,1,42,5,5,5,5,5,5,5,5,5],
#[5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,49,1,1],
#[5,5,5,5,5,5,5,5,5,44,5,5,50,1,51,1,1,1,1],
#[5,5,52,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,46,5,5,50,1,51,1,1,1,1],
#[5,5,5,53,1,1,1,1,41,1,5,5,4,1,1,1,1,41,1],
#[5,5,5,53,1,1,1,1,41,5,5,5,4,1,1,1,1,41,1],
#[5,5,5,5,5,5,5,5,5,5,5,54,1,1,23,1,1,1,1],
#[5,21,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,9,5,54,1,1,23,1,1,1,1],
#[5,5,5,5,21,5,5,22,1,1,1,1,1,1,1,1,1,1,1],
#[5,11,1,1,1,1,1,1,1,1,11,1,1,1,1,1,1,1,1],
#[5,5,5,5,5,5,5,5,5,5,5,33,1,1,1,1,1,1,1]
]
def minFinal3 : Array (Array Bool) := #[
#[true,true,true,true,true,true,true,false,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,false,false,true,true,true],
#[true,true,true,true,true,true,false,true,true,false,true],
#[true,false,true,true,true,true,false,true,true,true,true],
#[false,false,false,false,false,false,false,false,false,false,false],
#[true,false,false,false,false,true,true,true,true,true,true],
#[true,true,true,true,true,true,false,false,false,false,false],
#[false,false,false,false,false,false,false,false,false,false,true],
#[false,true,true,true,true,true,false,false,false,false,false],
#[true,false,false,false,false,true,true,true,true,true,true],
#[false,false,false,false,false,false,false,false,false,false,false],
#[false,false,false,false,false,true,false,false,false,false,false],
#[false,false,false,false,false,false,false,false,false,false,true],
#[true,false,false,false,false,false,false,true,false,true,true],
#[true,false,true,false,true,true,true,true,true,true,true],
#[false,false,false,false,false,false,false,true,true,false,true],
#[true,false,true,true,false,true,true,true,true,true,true],
#[true,false,false,false,false,false,true,true,true,true,true],
#[true,false,false,false,false,true,false,false,false,true,true],
#[true,false,false,false,false,true,false,false,false,true,true],
#[false,false,false,false,false,false,false,false,false,false,true],
#[false,false,false,false,false,true,true,true,true,true,true],
#[true,false,true,true,true,true,true,true,true,true,true],
#[true,false,false,false,false,true,true,true,true,true,true],
#[false,false,false,false,false,false,false,false,false,false,true],
#[false,false,false,true,false,true,true,true,true,true,true],
#[false,false,false,false,false,false,false,false,true,false,true],
#[false,false,false,false,false,false,true,true,true,true,true],
#[false,false,false,false,false,false,false,false,true,false,true],
#[false,false,false,true,false,true,true,true,true,true,true],
#[false,false,false,false,false,true,false,false,false,false,true],
#[false,false,false,false,false,true,false,false,false,false,true],
#[false,false,false,false,false,false,false,false,false,false,true],
#[true,false,false,false,true,true,true,true,true,true,true],
#[true,false,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,false,false,false,false,true,true,true],
#[true,false,true,true,false,true,true,true,true,true,true],
#[false,false,false,false,false,false,false,true,true,false,true],
#[true,false,true,false,true,true,true,true,true,true,true],
#[true,false,false,false,false,false,false,true,false,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,false,true,false,false,false,false,false],
#[false,false,false,false,false,false,false,false,false,true,true],
#[false,false,false,false,false,false,false,true,true,true,true],
#[false,false,false,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,false,true,true,true,true],
#[false,false,false,true,true,true,false,false,true,true,true],
#[false,false,false,true,true,true,false,false,true,true,true],
#[true,false,false,false,false,false,false,true,true,true,true],
#[true,false,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,false,true,true,true,true],
#[false,false,false,false,false,true,true,true,true,true,true],
#[true,false,true,true,true,true,false,true,true,true,true],
#[false,false,false,false,false,false,false,true,true,true,true]
]
def min3 : DFA 55 := arrDFA (by decide) minTr3 minFinal3 1
def map3Data : Array Nat := #[0,1,2,1,3,1,1,1,4,1,1,1,1,1,1,5,6,1,7,8,9,10,1,1,1,1,1,1,1,1,1,1,1,5,11,5,11,5,12,13,14,15,16,17,18,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,41,42,43,44,45,46,47,48,49,50,51,52,53,54]
def map3 : Fin 101 → Fin 55 := arrMap (by decide) map3Data
theorem map3_init : map3 raw3.start = min3.start := by decide +kernel
theorem map3_empty : map3 1 = (1 : Fin 55) := by decide +kernel
theorem map3_step_chunk0 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+0,by have := a.isLt; omega⟩
    map3 (raw3.step i q.val) = min3.step (map3 i) q.val := by decide +kernel
theorem map3_step_chunk12 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+12,by have := a.isLt; omega⟩
    map3 (raw3.step i q.val) = min3.step (map3 i) q.val := by decide +kernel
theorem map3_step_chunk24 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+24,by have := a.isLt; omega⟩
    map3 (raw3.step i q.val) = min3.step (map3 i) q.val := by decide +kernel
theorem map3_step_chunk36 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+36,by have := a.isLt; omega⟩
    map3 (raw3.step i q.val) = min3.step (map3 i) q.val := by decide +kernel
theorem map3_step_chunk48 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+48,by have := a.isLt; omega⟩
    map3 (raw3.step i q.val) = min3.step (map3 i) q.val := by decide +kernel
theorem map3_step_chunk60 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+60,by have := a.isLt; omega⟩
    map3 (raw3.step i q.val) = min3.step (map3 i) q.val := by decide +kernel
theorem map3_step_chunk72 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+72,by have := a.isLt; omega⟩
    map3 (raw3.step i q.val) = min3.step (map3 i) q.val := by decide +kernel
theorem map3_step_chunk84 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+84,by have := a.isLt; omega⟩
    map3 (raw3.step i q.val) = min3.step (map3 i) q.val := by decide +kernel
theorem map3_step_chunk96 : ∀ (a : Fin 5) (q : Fin 19),
    let i : Fin 101 := ⟨a.val+96,by have := a.isLt; omega⟩
    map3 (raw3.step i q.val) = min3.step (map3 i) q.val := by decide +kernel
theorem map3_step : ∀ (i : Fin 101) (q : Fin 19), map3 (raw3.step i q.val) = min3.step (map3 i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<12
  · have hh : i.val-0<12 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (map3_step_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh12 : i.val<24
    · have hh : i.val-12<12 := by omega
      have he : (⟨(i.val-12)+12,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-12+12=i.val; omega)
      simpa only [he] using (map3_step_chunk12 ⟨i.val-12,hh⟩ q)
    ·
      by_cases hh24 : i.val<36
      · have hh : i.val-24<12 := by omega
        have he : (⟨(i.val-24)+24,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-24+24=i.val; omega)
        simpa only [he] using (map3_step_chunk24 ⟨i.val-24,hh⟩ q)
      ·
        by_cases hh36 : i.val<48
        · have hh : i.val-36<12 := by omega
          have he : (⟨(i.val-36)+36,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-36+36=i.val; omega)
          simpa only [he] using (map3_step_chunk36 ⟨i.val-36,hh⟩ q)
        ·
          by_cases hh48 : i.val<60
          · have hh : i.val-48<12 := by omega
            have he : (⟨(i.val-48)+48,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-48+48=i.val; omega)
            simpa only [he] using (map3_step_chunk48 ⟨i.val-48,hh⟩ q)
          ·
            by_cases hh60 : i.val<72
            · have hh : i.val-60<12 := by omega
              have he : (⟨(i.val-60)+60,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-60+60=i.val; omega)
              simpa only [he] using (map3_step_chunk60 ⟨i.val-60,hh⟩ q)
            ·
              by_cases hh72 : i.val<84
              · have hh : i.val-72<12 := by omega
                have he : (⟨(i.val-72)+72,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-72+72=i.val; omega)
                simpa only [he] using (map3_step_chunk72 ⟨i.val-72,hh⟩ q)
              ·
                by_cases hh84 : i.val<96
                · have hh : i.val-84<12 := by omega
                  have he : (⟨(i.val-84)+84,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-84+84=i.val; omega)
                  simpa only [he] using (map3_step_chunk84 ⟨i.val-84,hh⟩ q)
                ·
                  have hh : i.val-96<5 := by omega
                  have he : (⟨(i.val-96)+96,by omega⟩ : Fin 101) = i := Fin.ext (by change i.val-96+96=i.val; omega)
                  simpa only [he] using (map3_step_chunk96 ⟨i.val-96,hh⟩ q)
#print axioms map3_init
#print axioms map3_empty
#print axioms map3_step
#print axioms map3_step_chunk0
#print axioms map3_step_chunk12
#print axioms map3_step_chunk24
#print axioms map3_step_chunk36
#print axioms map3_step_chunk48
#print axioms map3_step_chunk60
#print axioms map3_step_chunk72
#print axioms map3_step_chunk84
#print axioms map3_step_chunk96
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
