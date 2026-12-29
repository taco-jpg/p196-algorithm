import CenterRowsAdapter
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def c1RowsData : Array (List (Nat × Fin 1)) := #[
[(0,0)],
[],
[(1,0),(12,0)],
[(1,0),(13,0)],
[(24,0),(36,0)],
[(25,0),(37,0)],
[(26,0),(38,0)],
[(27,0),(39,0)],
[(28,0),(40,0)],
[(29,0),(41,0)],
[(30,0),(42,0)],
[(31,0),(43,0)],
[(32,0),(44,0)],
[(23,0),(34,0)],
[(2,0),(14,0)],
[(3,0),(15,0)],
[(4,0),(16,0)],
[(5,0),(17,0)],
[(6,0),(18,0)],
[(7,0),(19,0)],
[(8,0),(20,0)],
[(9,0),(21,0)],
[(10,0),(22,0)],
[(33,0),(35,0)],
[(11,0),(13,0)]
]
def c1RawTr : Array (Array Nat) := #[
#[1,2,2,2,2,2,2,2,2,3,4,5,6,7,8,9,10,11,12],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[2,2,2,2,2,2,2,2,2,2,13,13,13,13,13,13,13,13,13],
#[2,2,2,2,2,2,2,2,2,3,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[2,2,2,2,2,2,2,2,2,13,13,13,13,13,13,13,13,13,13],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12]
]
def c1Tr : Array (Array Nat) := #[
#[1,2,2,2,2,2,2,2,2,3,4,5,6,7,8,9,10,11,12],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[2,2,2,2,2,2,2,2,2,2,13,13,13,13,13,13,13,13,13],
#[2,2,2,2,2,2,2,2,2,3,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[2,2,2,2,2,2,2,2,2,13,13,13,13,13,13,13,13,13,13],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,23,4,5,6,7,8,9,10,11,12],
#[14,15,16,17,18,19,20,21,22,24,4,5,6,7,8,9,10,11,12]
]
def c1MapData : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]
def c1Signatures : Array (Array (List (Option Nat))) := #[
#[[],[],[some 4],[some 8],[some 12],[some 16],[none],[none],[none],[none],[none]],
#[[],[],[],[],[],[],[],[],[],[],[]],
#[[none],[some 0],[some 4],[some 8],[some 12],[some 16],[some 0],[some 4],[some 8],[some 12],[some 16]],
#[[none],[some 0],[some 4],[some 8],[some 12],[some 16],[none],[none],[none],[none],[none]],
#[[some 2],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 4],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 6],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 8],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 10],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 12],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 14],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 16],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 18],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[none],[some 2],[some 6],[some 10],[some 14],[some 18],[some 2],[some 6],[some 10],[some 14],[some 18]],
#[[some 0],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 2],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 4],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 6],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 8],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 10],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 12],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 14],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 16],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 0],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]],
#[[some 18],[none],[none],[none],[none],[none],[none],[none],[none],[none],[none]]
]
def c1Rows (a : Fin 25) := c1RowsData[a.val]!
def c1Raw : DFA 25 where
  positive := by decide
  step := arrStep (by decide) c1RawTr 1
  final _ _ := true
def c1Min : DFA 25 where
  positive := by decide
  step := arrStep (by decide) c1Tr 1
  final _ _ := true
def c1Map : Fin 25 → Fin 25 := arrMap (by decide) c1MapData
def c1Signature (a : Fin 25) (c : Option Nat) : List (Option Nat) :=
  if CenterValid c then c1Signatures[a.val]![centerCode c]! else []
theorem c1_raw_init : c1Rows c1Raw.start=[(0,centerObs0.start)] := by decide +kernel
theorem c1_raw_empty : c1Rows 1=[] := by decide +kernel
theorem c1_map_init : c1Map c1Raw.start=c1Min.start := by decide +kernel
theorem c1_map_empty : c1Map 1=(1:Fin 25) := by decide +kernel
#print axioms c1_raw_init
#print axioms c1_raw_empty
#print axioms c1_map_init
#print axioms c1_map_empty
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
