import Head12Layer1
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000

def rows2Data : Array (List (PreCell 4)) := #[
[(0,0)],
[],
[(1,1),(12,1)],
[(1,2),(12,1)],
[(1,1),(13,1)],
[(24,1),(36,1)],
[(25,1),(37,1)],
[(26,1),(38,1)],
[(27,1),(39,1)],
[(28,1),(40,1)],
[(29,2),(41,2)],
[(30,1),(42,1)],
[(31,1),(43,1)],
[(32,1),(44,1)],
[(23,1),(34,1)],
[(1,3),(12,3)],
[(1,3),(12,2)],
[(29,1),(41,1)],
[(2,1),(14,1)],
[(3,1),(15,1)],
[(4,1),(16,1)],
[(5,1),(17,1)],
[(6,1),(18,1)],
[(7,1),(19,1)],
[(8,1),(20,1)],
[(9,1),(21,1)],
[(10,1),(22,1)],
[(33,1),(35,1)],
[(2,3),(14,3)],
[(3,3),(15,3)],
[(4,3),(16,3)],
[(5,2),(17,2)],
[(33,3),(35,3)],
[(24,3),(36,3)],
[(25,3),(37,3)],
[(26,2),(38,2)],
[(23,3),(34,3)],
[(23,3),(34,2)],
[(11,1),(13,1)],
[(5,3),(17,3)],
[(6,3),(18,3)],
[(7,3),(19,3)],
[(8,3),(20,3)],
[(9,3),(21,3)],
[(10,3),(22,3)],
[(11,3),(13,3)],
[(26,3),(38,3)],
[(27,3),(39,3)],
[(28,3),(40,3)],
[(29,3),(41,3)],
[(30,3),(42,3)],
[(31,3),(43,3)],
[(32,3),(44,3)],
[(8,2),(20,2)],
[(23,2),(34,1)]
]
def rawTr2 : Array (Array Nat) := #[
#[1,2,2,3,2,2,2,2,2,4,5,6,7,8,9,10,11,12,13],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[2,2,2,2,2,2,2,2,2,2,14,14,14,14,14,14,14,14,14],
#[15,15,15,15,16,2,2,2,2,2,14,14,14,14,14,14,14,14,14],
#[2,2,2,2,2,2,2,2,2,4,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,27,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,27,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,27,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,27,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,27,5,6,7,8,9,17,11,12,13],
#[28,29,30,31,22,23,24,25,26,32,33,34,35,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,27,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,27,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,27,5,6,7,8,9,17,11,12,13],
#[2,2,2,2,2,2,2,2,2,14,14,14,14,14,14,14,14,14,14],
#[15,15,15,15,15,15,15,15,15,15,36,36,36,36,36,36,36,36,36],
#[15,15,15,15,15,15,15,15,15,16,36,36,36,36,37,14,14,14,14],
#[18,19,20,21,22,23,24,25,26,27,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,38,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,38,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,38,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,38,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,38,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,38,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,38,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,38,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,38,5,6,7,8,9,17,11,12,13],
#[18,19,20,21,22,23,24,25,26,27,5,6,7,8,9,17,11,12,13],
#[28,29,30,39,40,41,42,43,44,45,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,45,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,45,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,53,25,26,38,33,34,46,47,48,10,11,12,13],
#[28,29,30,39,40,41,42,43,44,32,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,32,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,32,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,53,25,26,32,33,34,46,47,48,10,11,12,13],
#[15,15,15,15,15,15,15,15,15,36,36,36,36,36,36,36,36,36,36],
#[15,15,15,15,15,15,15,15,15,36,36,36,36,36,54,14,14,14,14],
#[18,19,20,21,22,23,24,25,26,38,5,6,7,8,9,17,11,12,13],
#[28,29,30,39,40,41,42,43,44,45,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,45,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,45,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,45,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,45,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,45,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,45,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,32,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,32,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,32,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,32,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,32,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,32,33,34,46,47,48,49,50,51,52],
#[28,29,30,39,40,41,42,43,44,32,33,34,46,47,48,49,50,51,52],
#[28,29,30,31,22,23,24,25,26,38,33,34,35,8,9,17,11,12,13],
#[15,15,15,15,3,2,2,2,2,54,14,14,14,14,14,14,14,14,14]
]
def rawRows2 (a : Fin 55) : List (PreCell 4) := rows2Data[a.val]!
def rawStep2 : Fin 55 → Nat → Fin 55 := arrStep (by decide) rawTr2 1
theorem init2 : rawRows2 0 = [init min1] := by decide +kernel
theorem empty2 : rawRows2 1 = [] := by decide +kernel
theorem exact2_chunk0 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 55 := ⟨a.val+0,by have := a.isLt; omega⟩
    rawRows2 (rawStep2 i q.val) = nextSet min1 (rawRows2 i) q.val := by decide +kernel
theorem exact2_chunk12 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 55 := ⟨a.val+12,by have := a.isLt; omega⟩
    rawRows2 (rawStep2 i q.val) = nextSet min1 (rawRows2 i) q.val := by decide +kernel
theorem exact2_chunk24 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 55 := ⟨a.val+24,by have := a.isLt; omega⟩
    rawRows2 (rawStep2 i q.val) = nextSet min1 (rawRows2 i) q.val := by decide +kernel
theorem exact2_chunk36 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 55 := ⟨a.val+36,by have := a.isLt; omega⟩
    rawRows2 (rawStep2 i q.val) = nextSet min1 (rawRows2 i) q.val := by decide +kernel
theorem exact2_chunk48 : ∀ (a : Fin 7) (q : Fin 19),
    let i : Fin 55 := ⟨a.val+48,by have := a.isLt; omega⟩
    rawRows2 (rawStep2 i q.val) = nextSet min1 (rawRows2 i) q.val := by decide +kernel
theorem exact2 : ∀ (i : Fin 55) (q : Fin 19), rawRows2 (rawStep2 i q.val) = nextSet min1 (rawRows2 i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<12
  · have hh : i.val-0<12 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (exact2_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh12 : i.val<24
    · have hh : i.val-12<12 := by omega
      have he : (⟨(i.val-12)+12,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-12+12=i.val; omega)
      simpa only [he] using (exact2_chunk12 ⟨i.val-12,hh⟩ q)
    ·
      by_cases hh24 : i.val<36
      · have hh : i.val-24<12 := by omega
        have he : (⟨(i.val-24)+24,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-24+24=i.val; omega)
        simpa only [he] using (exact2_chunk24 ⟨i.val-24,hh⟩ q)
      ·
        by_cases hh36 : i.val<48
        · have hh : i.val-36<12 := by omega
          have he : (⟨(i.val-36)+36,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-36+36=i.val; omega)
          simpa only [he] using (exact2_chunk36 ⟨i.val-36,hh⟩ q)
        ·
          have hh : i.val-48<7 := by omega
          have he : (⟨(i.val-48)+48,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-48+48=i.val; omega)
          simpa only [he] using (exact2_chunk48 ⟨i.val-48,hh⟩ q)
def cert2 : TableCert min1 55 := tableOfArrays min1 (by decide) rawRows2 rawStep2 1
  init2 empty2 exact2 (fun i q h => by simp [rawStep2,arrStep,h])
def raw2 : DFA 55 := filter min1 cert2
def minTr2 : Array (Array Nat) := #[
#[1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[4,4,4,4,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[4,4,4,6,1,1,1,1,1,4,4,4,7,1,1,1,1,1,1],
#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],
#[4,4,4,4,4,4,4,4,4,5,4,4,4,4,8,1,1,1,1],
#[4,4,4,4,4,4,9,1,1,1,4,4,4,4,4,3,1,1,1],
#[4,4,4,4,4,4,9,1,1,4,4,4,4,4,4,3,1,1,1],
#[4,4,4,4,4,4,4,4,4,4,4,4,4,4,10,1,1,1,1],
#[4,4,4,6,1,1,1,1,1,1,4,4,7,1,1,1,1,1,1],
#[4,4,4,4,2,1,1,1,1,10,1,1,1,1,1,1,1,1,1]
]
def minFinal2 : Array (Array Bool) := #[
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,true,true,true,true,true,true,true],
#[true,false,false,true,true,true,false,false,true,true,true],
#[false,false,false,false,false,false,false,false,false,false,false],
#[false,false,false,false,false,false,false,false,false,true,true],
#[false,false,false,false,false,true,false,false,false,true,true],
#[false,false,false,false,false,true,false,false,false,true,true],
#[false,false,false,false,false,false,false,false,true,true,true],
#[true,false,false,true,true,true,false,false,true,true,true],
#[true,false,false,true,true,true,true,true,true,true,true]
]
def min2 : DFA 11 := arrDFA (by decide) minTr2 minFinal2 1
def map2Data : Array Nat := #[0,1,1,2,1,1,1,1,1,1,3,1,1,1,1,4,5,1,1,1,1,1,1,1,1,1,1,1,4,4,4,6,4,4,4,7,4,8,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,9,10]
def map2 : Fin 55 → Fin 11 := arrMap (by decide) map2Data
theorem map2_init : map2 raw2.start = min2.start := by decide +kernel
theorem map2_empty : map2 1 = (1 : Fin 11) := by decide +kernel
theorem map2_step_chunk0 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 55 := ⟨a.val+0,by have := a.isLt; omega⟩
    map2 (raw2.step i q.val) = min2.step (map2 i) q.val := by decide +kernel
theorem map2_step_chunk12 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 55 := ⟨a.val+12,by have := a.isLt; omega⟩
    map2 (raw2.step i q.val) = min2.step (map2 i) q.val := by decide +kernel
theorem map2_step_chunk24 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 55 := ⟨a.val+24,by have := a.isLt; omega⟩
    map2 (raw2.step i q.val) = min2.step (map2 i) q.val := by decide +kernel
theorem map2_step_chunk36 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 55 := ⟨a.val+36,by have := a.isLt; omega⟩
    map2 (raw2.step i q.val) = min2.step (map2 i) q.val := by decide +kernel
theorem map2_step_chunk48 : ∀ (a : Fin 7) (q : Fin 19),
    let i : Fin 55 := ⟨a.val+48,by have := a.isLt; omega⟩
    map2 (raw2.step i q.val) = min2.step (map2 i) q.val := by decide +kernel
theorem map2_step : ∀ (i : Fin 55) (q : Fin 19), map2 (raw2.step i q.val) = min2.step (map2 i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<12
  · have hh : i.val-0<12 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (map2_step_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh12 : i.val<24
    · have hh : i.val-12<12 := by omega
      have he : (⟨(i.val-12)+12,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-12+12=i.val; omega)
      simpa only [he] using (map2_step_chunk12 ⟨i.val-12,hh⟩ q)
    ·
      by_cases hh24 : i.val<36
      · have hh : i.val-24<12 := by omega
        have he : (⟨(i.val-24)+24,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-24+24=i.val; omega)
        simpa only [he] using (map2_step_chunk24 ⟨i.val-24,hh⟩ q)
      ·
        by_cases hh36 : i.val<48
        · have hh : i.val-36<12 := by omega
          have he : (⟨(i.val-36)+36,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-36+36=i.val; omega)
          simpa only [he] using (map2_step_chunk36 ⟨i.val-36,hh⟩ q)
        ·
          have hh : i.val-48<7 := by omega
          have he : (⟨(i.val-48)+48,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-48+48=i.val; omega)
          simpa only [he] using (map2_step_chunk48 ⟨i.val-48,hh⟩ q)
theorem map2_final_chunk0 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 55 := ⟨a.val+0,by have := a.isLt; omega⟩
    raw2.final i (slotCenter q.val) = min2.final (map2 i) (slotCenter q.val) := by decide +kernel
theorem map2_final_chunk12 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 55 := ⟨a.val+12,by have := a.isLt; omega⟩
    raw2.final i (slotCenter q.val) = min2.final (map2 i) (slotCenter q.val) := by decide +kernel
theorem map2_final_chunk24 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 55 := ⟨a.val+24,by have := a.isLt; omega⟩
    raw2.final i (slotCenter q.val) = min2.final (map2 i) (slotCenter q.val) := by decide +kernel
theorem map2_final_chunk36 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 55 := ⟨a.val+36,by have := a.isLt; omega⟩
    raw2.final i (slotCenter q.val) = min2.final (map2 i) (slotCenter q.val) := by decide +kernel
theorem map2_final_chunk48 : ∀ (a : Fin 7) (q : Fin 11),
    let i : Fin 55 := ⟨a.val+48,by have := a.isLt; omega⟩
    raw2.final i (slotCenter q.val) = min2.final (map2 i) (slotCenter q.val) := by decide +kernel
theorem map2_final : ∀ (i : Fin 55) (q : Fin 11), raw2.final i (slotCenter q.val) = min2.final (map2 i) (slotCenter q.val) := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<12
  · have hh : i.val-0<12 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (map2_final_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh12 : i.val<24
    · have hh : i.val-12<12 := by omega
      have he : (⟨(i.val-12)+12,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-12+12=i.val; omega)
      simpa only [he] using (map2_final_chunk12 ⟨i.val-12,hh⟩ q)
    ·
      by_cases hh24 : i.val<36
      · have hh : i.val-24<12 := by omega
        have he : (⟨(i.val-24)+24,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-24+24=i.val; omega)
        simpa only [he] using (map2_final_chunk24 ⟨i.val-24,hh⟩ q)
      ·
        by_cases hh36 : i.val<48
        · have hh : i.val-36<12 := by omega
          have he : (⟨(i.val-36)+36,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-36+36=i.val; omega)
          simpa only [he] using (map2_final_chunk36 ⟨i.val-36,hh⟩ q)
        ·
          have hh : i.val-48<7 := by omega
          have he : (⟨(i.val-48)+48,by omega⟩ : Fin 55) = i := Fin.ext (by change i.val-48+48=i.val; omega)
          simpa only [he] using (map2_final_chunk48 ⟨i.val-48,hh⟩ q)
def quotient2 : SelectorQuotient raw2 min2 :=
  quotientOfTables min1 cert2 min2 map2 map2_init map2_step
    (fun a q h => by
      change map2 (rawStep2 a q) = arrStep (by decide : 0<11) minTr2 1 (map2 a) q
      simp [rawStep2,arrStep,h,map2_empty]) map2_final
    (fun a c h => by change arrFinal minFinal2 a c = true; simp [arrFinal,h])
theorem selector2_exact (w : Word) : min2.accepts w ↔ ∀ v, Link w v → min1.accepts v :=
  quotient_filter_exact min1 cert2 min2 quotient2 w
#print axioms init2
#print axioms empty2
#print axioms exact2
#print axioms map2_init
#print axioms map2_empty
#print axioms map2_step
#print axioms map2_final
#print axioms selector2_exact
#print axioms exact2_chunk0
#print axioms exact2_chunk12
#print axioms exact2_chunk24
#print axioms exact2_chunk36
#print axioms exact2_chunk48
#print axioms map2_step_chunk0
#print axioms map2_step_chunk12
#print axioms map2_step_chunk24
#print axioms map2_step_chunk36
#print axioms map2_step_chunk48
#print axioms map2_final_chunk0
#print axioms map2_final_chunk12
#print axioms map2_final_chunk24
#print axioms map2_final_chunk36
#print axioms map2_final_chunk48
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
