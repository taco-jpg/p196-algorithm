import HeadDepth3
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def head12 : DFA 3 where
  positive := by decide
  step a q := if a.val=0 then if q=12 then 1 else 2 else a
  final a _ := decide (a.val ≠ 1)

def rows1Data : Array (List (PreCell 3)) := #[
[(0,0)],
[],
[(1,2),(12,2)],
[(1,1),(12,2)],
[(1,2),(13,2)],
[(24,2),(36,2)],
[(25,2),(37,2)],
[(26,2),(38,2)],
[(27,2),(39,2)],
[(28,2),(40,2)],
[(29,2),(41,2)],
[(30,2),(42,2)],
[(31,2),(43,2)],
[(32,2),(44,2)],
[(23,2),(34,2)],
[(1,1),(12,1)],
[(2,2),(14,2)],
[(3,2),(15,2)],
[(4,2),(16,2)],
[(5,2),(17,2)],
[(6,2),(18,2)],
[(7,2),(19,2)],
[(8,2),(20,2)],
[(9,2),(21,2)],
[(10,2),(22,2)],
[(33,2),(35,2)],
[(23,1),(34,1)],
[(11,2),(13,2)]
]
def rawTr1 : Array (Array Nat) := #[
#[1,2,2,2,2,2,3,2,2,4,5,6,7,8,9,10,11,12,13],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[2,2,2,2,2,2,2,2,2,2,14,14,14,14,14,14,14,14,14],
#[15,15,15,15,15,15,15,15,15,3,14,14,14,14,14,14,14,14,14],
#[2,2,2,2,2,2,2,2,2,4,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,25,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,25,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,25,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,25,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,25,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,25,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,25,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,25,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,25,5,6,7,8,9,10,11,12,13],
#[2,2,2,2,2,2,2,2,2,14,14,14,14,14,14,14,14,14,14],
#[15,15,15,15,15,15,15,15,15,15,26,26,26,26,26,26,26,26,26],
#[16,17,18,19,20,21,22,23,24,27,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,27,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,27,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,27,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,27,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,27,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,27,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,27,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,27,5,6,7,8,9,10,11,12,13],
#[16,17,18,19,20,21,22,23,24,25,5,6,7,8,9,10,11,12,13],
#[15,15,15,15,15,15,15,15,15,26,26,26,26,26,26,26,26,26,26],
#[16,17,18,19,20,21,22,23,24,27,5,6,7,8,9,10,11,12,13]
]
def rawRows1 (a : Fin 28) : List (PreCell 3) := rows1Data[a.val]!
def rawStep1 : Fin 28 → Nat → Fin 28 := arrStep (by decide) rawTr1 1
theorem init1 : rawRows1 0 = [init head12] := by decide +kernel
theorem empty1 : rawRows1 1 = [] := by decide +kernel
theorem exact1_chunk0 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 28 := ⟨a.val+0,by have := a.isLt; omega⟩
    rawRows1 (rawStep1 i q.val) = nextSet head12 (rawRows1 i) q.val := by decide +kernel
theorem exact1_chunk12 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 28 := ⟨a.val+12,by have := a.isLt; omega⟩
    rawRows1 (rawStep1 i q.val) = nextSet head12 (rawRows1 i) q.val := by decide +kernel
theorem exact1_chunk24 : ∀ (a : Fin 4) (q : Fin 19),
    let i : Fin 28 := ⟨a.val+24,by have := a.isLt; omega⟩
    rawRows1 (rawStep1 i q.val) = nextSet head12 (rawRows1 i) q.val := by decide +kernel
theorem exact1 : ∀ (i : Fin 28) (q : Fin 19), rawRows1 (rawStep1 i q.val) = nextSet head12 (rawRows1 i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<12
  · have hh : i.val-0<12 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 28) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (exact1_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh12 : i.val<24
    · have hh : i.val-12<12 := by omega
      have he : (⟨(i.val-12)+12,by omega⟩ : Fin 28) = i := Fin.ext (by change i.val-12+12=i.val; omega)
      simpa only [he] using (exact1_chunk12 ⟨i.val-12,hh⟩ q)
    ·
      have hh : i.val-24<4 := by omega
      have he : (⟨(i.val-24)+24,by omega⟩ : Fin 28) = i := Fin.ext (by change i.val-24+24=i.val; omega)
      simpa only [he] using (exact1_chunk24 ⟨i.val-24,hh⟩ q)
def cert1 : TableCert head12 28 := tableOfArrays head12 (by decide) rawRows1 rawStep1 1
  init1 empty1 exact1 (fun i q h => by simp [rawStep1,arrStep,h])
def raw1 : DFA 28 := filter head12 cert1
def minTr1 : Array (Array Nat) := #[
#[1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[3,3,3,3,3,3,3,3,3,2,1,1,1,1,1,1,1,1,1],
#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
]
def minFinal1 : Array (Array Bool) := #[
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,false,false,true,true,true,true,true],
#[false,false,false,false,false,false,false,false,false,false,false]
]
def min1 : DFA 4 := arrDFA (by decide) minTr1 minFinal1 1
def map1Data : Array Nat := #[0,1,1,2,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1]
def map1 : Fin 28 → Fin 4 := arrMap (by decide) map1Data
theorem map1_init : map1 raw1.start = min1.start := by decide +kernel
theorem map1_empty : map1 1 = (1 : Fin 4) := by decide +kernel
theorem map1_step_chunk0 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 28 := ⟨a.val+0,by have := a.isLt; omega⟩
    map1 (raw1.step i q.val) = min1.step (map1 i) q.val := by decide +kernel
theorem map1_step_chunk12 : ∀ (a : Fin 12) (q : Fin 19),
    let i : Fin 28 := ⟨a.val+12,by have := a.isLt; omega⟩
    map1 (raw1.step i q.val) = min1.step (map1 i) q.val := by decide +kernel
theorem map1_step_chunk24 : ∀ (a : Fin 4) (q : Fin 19),
    let i : Fin 28 := ⟨a.val+24,by have := a.isLt; omega⟩
    map1 (raw1.step i q.val) = min1.step (map1 i) q.val := by decide +kernel
theorem map1_step : ∀ (i : Fin 28) (q : Fin 19), map1 (raw1.step i q.val) = min1.step (map1 i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<12
  · have hh : i.val-0<12 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 28) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (map1_step_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh12 : i.val<24
    · have hh : i.val-12<12 := by omega
      have he : (⟨(i.val-12)+12,by omega⟩ : Fin 28) = i := Fin.ext (by change i.val-12+12=i.val; omega)
      simpa only [he] using (map1_step_chunk12 ⟨i.val-12,hh⟩ q)
    ·
      have hh : i.val-24<4 := by omega
      have he : (⟨(i.val-24)+24,by omega⟩ : Fin 28) = i := Fin.ext (by change i.val-24+24=i.val; omega)
      simpa only [he] using (map1_step_chunk24 ⟨i.val-24,hh⟩ q)
theorem map1_final_chunk0 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 28 := ⟨a.val+0,by have := a.isLt; omega⟩
    raw1.final i (slotCenter q.val) = min1.final (map1 i) (slotCenter q.val) := by decide +kernel
theorem map1_final_chunk12 : ∀ (a : Fin 12) (q : Fin 11),
    let i : Fin 28 := ⟨a.val+12,by have := a.isLt; omega⟩
    raw1.final i (slotCenter q.val) = min1.final (map1 i) (slotCenter q.val) := by decide +kernel
theorem map1_final_chunk24 : ∀ (a : Fin 4) (q : Fin 11),
    let i : Fin 28 := ⟨a.val+24,by have := a.isLt; omega⟩
    raw1.final i (slotCenter q.val) = min1.final (map1 i) (slotCenter q.val) := by decide +kernel
theorem map1_final : ∀ (i : Fin 28) (q : Fin 11), raw1.final i (slotCenter q.val) = min1.final (map1 i) (slotCenter q.val) := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<12
  · have hh : i.val-0<12 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 28) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (map1_final_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh12 : i.val<24
    · have hh : i.val-12<12 := by omega
      have he : (⟨(i.val-12)+12,by omega⟩ : Fin 28) = i := Fin.ext (by change i.val-12+12=i.val; omega)
      simpa only [he] using (map1_final_chunk12 ⟨i.val-12,hh⟩ q)
    ·
      have hh : i.val-24<4 := by omega
      have he : (⟨(i.val-24)+24,by omega⟩ : Fin 28) = i := Fin.ext (by change i.val-24+24=i.val; omega)
      simpa only [he] using (map1_final_chunk24 ⟨i.val-24,hh⟩ q)
def quotient1 : SelectorQuotient raw1 min1 :=
  quotientOfTables head12 cert1 min1 map1 map1_init map1_step
    (fun a q h => by
      change map1 (rawStep1 a q) = arrStep (by decide : 0<4) minTr1 1 (map1 a) q
      simp [rawStep1,arrStep,h,map1_empty]) map1_final
    (fun a c h => by change arrFinal minFinal1 a c = true; simp [arrFinal,h])
theorem selector1_exact (w : Word) : min1.accepts w ↔ ∀ v, Link w v → head12.accepts v :=
  quotient_filter_exact head12 cert1 min1 quotient1 w
#print axioms init1
#print axioms empty1
#print axioms exact1
#print axioms map1_init
#print axioms map1_empty
#print axioms map1_step
#print axioms map1_final
#print axioms selector1_exact
#print axioms exact1_chunk0
#print axioms exact1_chunk12
#print axioms exact1_chunk24
#print axioms map1_step_chunk0
#print axioms map1_step_chunk12
#print axioms map1_step_chunk24
#print axioms map1_final_chunk0
#print axioms map1_final_chunk12
#print axioms map1_final_chunk24
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
