import SelectorQuotient
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head3Data
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def head3 : DFA 3 where
  positive := by decide
  step a q := if a.val=0 then if q=3 then 1 else 2 else a
  final a _ := decide (a.val ≠ 1)

def rows1Data : Array (List (PreCell 3)) := #[
[(0,0)],
[],
[(1,2),(12,1)],
[(1,2),(12,2)],
[(1,2),(13,2)],
[(24,2),(36,2)],
[(25,2),(37,2)],
[(26,1),(38,1)],
[(27,2),(39,2)],
[(28,2),(40,2)],
[(29,2),(41,2)],
[(30,2),(42,2)],
[(31,2),(43,2)],
[(32,2),(44,2)],
[(23,1),(34,1)],
[(23,2),(34,2)],
[(26,2),(38,2)],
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
[(24,1),(36,1)],
[(25,1),(37,1)],
[(27,1),(39,1)],
[(28,1),(40,1)],
[(29,1),(41,1)],
[(30,1),(42,1)],
[(31,1),(43,1)],
[(32,1),(44,1)],
[(1,1),(12,1)],
[(11,2),(13,2)],
[(11,1),(13,1)]
]
def rawTr1 : Array (Array Nat) := #[
#[1,2,3,3,3,3,3,3,3,4,5,6,7,8,9,10,11,12,13],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[3,3,3,3,3,3,3,3,3,2,14,14,14,14,14,14,14,14,14],
#[3,3,3,3,3,3,3,3,3,3,15,15,15,15,15,15,15,15,15],
#[3,3,3,3,3,3,3,3,3,4,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,26,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,26,5,6,16,8,9,10,11,12,13],
#[27,28,29,30,31,32,33,34,35,36,37,38,7,39,40,41,42,43,44],
#[17,18,19,20,21,22,23,24,25,26,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,26,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,26,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,26,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,26,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,26,5,6,16,8,9,10,11,12,13],
#[45,45,45,45,45,45,45,45,45,14,14,14,14,14,14,14,14,14,14],
#[3,3,3,3,3,3,3,3,3,15,15,15,15,15,15,15,15,15,15],
#[17,18,19,20,21,22,23,24,25,26,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,46,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,46,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,46,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,46,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,46,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,46,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,46,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,46,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,46,5,6,16,8,9,10,11,12,13],
#[17,18,19,20,21,22,23,24,25,26,5,6,16,8,9,10,11,12,13],
#[27,28,29,30,31,32,33,34,35,47,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,47,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,47,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,47,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,47,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,47,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,47,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,47,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,47,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,36,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,36,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,36,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,36,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,36,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,36,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,36,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,36,37,38,7,39,40,41,42,43,44],
#[27,28,29,30,31,32,33,34,35,36,37,38,7,39,40,41,42,43,44],
#[45,45,45,45,45,45,45,45,45,45,14,14,14,14,14,14,14,14,14],
#[17,18,19,20,21,22,23,24,25,46,5,6,16,8,9,10,11,12,13],
#[27,28,29,30,31,32,33,34,35,47,37,38,7,39,40,41,42,43,44]
]
def rawRows1 (a : Fin 48) : List (PreCell 3) := rows1Data[a.val]!
def rawStep1 : Fin 48 → Nat → Fin 48 := arrStep (by decide) rawTr1 1
theorem init1 : rawRows1 0 = [init head3] := by decide +kernel
theorem empty1 : rawRows1 1 = [] := by decide +kernel
theorem exact1 : ∀ (i : Fin 48) (q : Fin 19),
    rawRows1 (rawStep1 i q.val) = nextSet head3 (rawRows1 i) q.val := by decide +kernel
def cert1 : TableCert head3 48 := tableOfArrays head3 (by decide) rawRows1 rawStep1 1
  init1 empty1 exact1 (fun i q h => by simp [rawStep1,arrStep,h])
def raw1 : DFA 48 := filter head3 cert1
def minTr1 : Array (Array Nat) := #[
#[1,2,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[1,1,1,1,1,1,1,1,1,2,3,3,3,3,3,3,3,3,3],
#[3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]
]
def minFinal1 : Array (Array Bool) := #[
#[true,true,true,true,true,true,true,false,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,false,false,false,false,false],
#[false,false,false,false,false,false,false,false,false,false,false]
]
def min1 : DFA 4 := arrDFA (by decide) minTr1 minFinal1 1
def map1Data : Array Nat := #[0,1,2,1,1,1,1,3,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,1,3]
def map1 : Fin 48 → Fin 4 := arrMap (by decide) map1Data
theorem map1_init : map1 raw1.start = min1.start := by decide +kernel
theorem map1_empty : map1 1 = (1 : Fin 4) := by decide +kernel
theorem map1_step : ∀ (a : Fin 48) (q : Fin 19),
    map1 (raw1.step a q.val) = min1.step (map1 a) q.val := by decide +kernel
theorem map1_final : ∀ (a : Fin 48) (z : Fin 11),
    raw1.final a (slotCenter z.val) = min1.final (map1 a) (slotCenter z.val) := by decide +kernel
def quotient1 : SelectorQuotient raw1 min1 :=
  quotientOfTables head3 cert1 min1 map1 map1_init map1_step
    (fun a q h => by
      change map1 (rawStep1 a q) = arrStep (by decide : 0<4) minTr1 1 (map1 a) q
      simp [rawStep1,arrStep,h,map1_empty]) map1_final
    (fun a c h => by change arrFinal minFinal1 a c = true; simp [arrFinal,h])
theorem selector1_exact (w : Word) : min1.accepts w ↔ ∀ v, Link w v → head3.accepts v :=
  quotient_filter_exact head3 cert1 min1 quotient1 w
#print axioms init1
#print axioms empty1
#print axioms exact1
#print axioms map1_init
#print axioms map1_empty
#print axioms map1_step
#print axioms map1_final
#print axioms selector1_exact

end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head3Data
