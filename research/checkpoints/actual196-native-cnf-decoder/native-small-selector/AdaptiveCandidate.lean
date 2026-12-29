import CompactCandidate
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedDFA Agent107.FoldedTransducer FinitePrefixCertificate Fusion196.Forward
open ProductTest TerminalGraph DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
def adaptiveTr : Array (Array Nat) := #[
#[1,2,3,3,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],
#[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
#[3,3,3,3,3,18,18,18,18,19,20,20,20,20,21,22,22,22,22],
#[3,3,3,3,3,18,18,18,18,23,20,20,20,20,20,24,24,24,24],
#[25,25,25,25,25,25,25,25,25,5,26,24,24,24,24,27,24,24,24],
#[25,25,25,25,25,25,25,25,25,5,24,24,24,24,24,24,24,24,24],
#[28,28,28,28,28,28,28,28,28,29,24,24,24,24,30,24,24,24,24],
#[31,31,31,31,31,31,31,31,31,7,24,24,24,24,24,24,24,24,24],
#[18,18,18,18,18,18,18,18,18,8,32,33,34,35,36,37,38,39,40],
#[41,42,43,44,45,46,47,48,49,50,51,10,52,12,13,14,15,53,40],
#[41,42,43,44,45,46,47,48,54,50,51,10,52,12,13,14,15,55,56],
#[41,42,43,44,45,46,57,58,59,50,51,10,52,12,13,60,61,62,63],
#[41,42,43,44,45,46,64,65,54,50,51,10,52,12,13,66,67,55,56],
#[41,42,43,44,45,68,64,65,54,50,51,10,52,12,69,66,67,55,56],
#[41,42,43,44,70,68,64,65,54,50,51,10,52,71,69,66,67,55,56],
#[41,42,43,72,70,68,64,65,54,50,51,10,73,71,69,66,67,55,56],
#[41,42,74,72,70,68,64,65,54,50,51,75,73,71,69,66,67,55,56],
#[41,76,74,72,70,68,64,65,54,50,77,75,73,71,69,66,67,55,56],
#[18,18,18,18,18,18,18,18,18,18,24,24,24,24,24,24,24,24,24],
#[18,18,18,18,18,18,18,18,18,19,20,20,20,20,21,22,22,22,22],
#[3,3,3,3,78,18,18,18,18,20,20,20,20,20,79,24,24,24,24],
#[3,3,3,3,78,18,18,18,18,20,20,20,20,20,80,22,22,22,22],
#[31,31,31,31,31,31,31,31,31,22,22,22,22,22,22,22,22,22,22],
#[18,18,18,18,18,18,18,18,18,23,20,20,20,20,20,24,24,24,24],
#[18,18,18,18,18,18,18,18,18,24,24,24,24,24,24,24,24,24,24],
#[25,25,25,25,25,25,25,25,25,25,81,81,81,81,81,81,81,81,81],
#[18,18,18,18,18,82,18,18,18,24,24,24,24,24,24,24,24,24,24],
#[18,18,18,18,18,18,18,18,18,27,24,24,24,24,24,26,24,24,24],
#[28,28,28,28,28,28,28,28,28,28,83,83,83,83,83,83,83,83,83],
#[28,28,28,28,28,28,28,28,28,29,84,84,84,84,84,84,84,84,84],
#[18,18,18,18,18,18,18,18,18,30,84,84,84,84,84,84,84,84,84],
#[31,31,31,31,31,31,31,31,31,31,22,22,22,22,22,22,22,22,22],
#[85,86,87,88,89,90,91,92,93,94,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,94,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,94,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,94,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,94,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,94,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,94,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,94,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,94,32,33,34,35,36,37,38,39,40],
#[41,42,43,44,45,46,47,48,95,96,51,10,52,12,13,14,15,16,17],
#[41,42,43,44,45,46,47,48,95,97,51,10,52,12,13,14,15,16,56],
#[41,42,43,44,45,46,47,48,54,97,51,10,52,12,13,14,15,55,56],
#[41,42,43,44,45,46,47,65,54,97,51,10,52,12,13,14,67,55,56],
#[41,42,43,44,45,46,64,65,54,97,51,10,52,12,13,66,67,55,56],
#[41,42,43,44,45,68,64,65,54,97,51,10,52,12,69,66,67,55,56],
#[41,42,43,44,70,68,64,65,54,97,51,10,52,71,69,66,67,55,56],
#[41,42,43,72,70,68,64,65,54,97,51,10,73,71,69,66,67,55,56],
#[41,98,87,88,89,90,91,92,93,99,9,33,34,35,36,37,38,39,40],
#[100,76,74,72,70,68,64,65,54,50,51,10,52,12,13,14,15,16,17],
#[41,42,43,44,45,46,47,48,95,50,51,10,52,12,13,14,15,16,56],
#[41,42,43,44,45,46,47,65,54,50,51,10,52,12,13,14,67,55,56],
#[41,98,87,88,89,90,91,92,93,50,9,33,34,35,36,37,38,39,40],
#[100,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,101,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,101,77,75,73,71,69,66,67,55,56],
#[41,42,43,102,103,104,105,58,59,106,51,10,11,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,106,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,106,114,115,116,107,108,109,61,62,63],
#[41,42,43,102,103,104,105,58,59,50,51,10,11,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,117,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,117,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,117,114,115,116,107,108,109,61,62,63],
#[100,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,101,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,101,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,101,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,101,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,101,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,101,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,101,77,75,73,71,69,66,67,55,56],
#[3,3,3,3,3,18,18,18,18,18,24,24,24,24,24,24,24,24,24],
#[3,3,3,3,78,18,18,18,18,79,24,24,24,24,24,24,24,24,24],
#[3,3,3,3,118,31,31,31,31,80,22,22,22,22,22,22,22,22,22],
#[25,25,25,25,25,25,25,25,25,81,81,81,81,81,81,81,81,81,81],
#[82,18,18,18,18,119,18,18,18,18,24,24,24,24,24,24,24,24,24],
#[28,28,28,28,28,28,28,28,28,83,83,83,83,83,83,83,83,83,83],
#[120,120,120,120,120,120,120,120,120,84,84,84,84,84,84,84,84,84,84],
#[85,86,87,88,89,90,91,92,93,99,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,99,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,99,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,99,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,99,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,99,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,99,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,99,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,99,32,33,34,35,36,37,38,39,40],
#[85,86,87,88,89,90,91,92,93,94,32,33,34,35,36,37,38,39,40],
#[41,42,74,72,70,68,64,65,54,97,51,75,73,71,69,66,67,55,56],
#[41,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[41,42,43,44,45,46,47,48,49,99,51,10,52,12,13,14,15,53,40],
#[85,86,87,88,89,90,91,92,93,99,32,33,34,35,36,37,38,39,40],
#[100,76,74,72,70,68,64,65,54,97,77,75,73,71,69,66,67,55,56],
#[100,76,74,72,70,68,64,65,54,101,77,75,73,71,69,66,67,55,56],
#[41,42,43,44,45,46,57,58,59,106,51,10,52,12,13,60,61,62,63],
#[110,111,112,113,103,104,105,58,59,106,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,106,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,106,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,106,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,117,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,117,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,117,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,106,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,106,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,106,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,106,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,117,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,117,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,117,114,115,116,107,108,109,61,62,63],
#[110,111,112,113,103,104,105,58,59,117,114,115,116,107,108,109,61,62,63],
#[3,3,3,3,2,31,31,31,31,31,22,22,22,22,22,22,22,22,22],
#[18,18,18,18,18,18,18,18,18,18,26,24,24,24,24,27,24,24,24],
#[120,120,120,120,120,120,120,120,120,120,84,84,84,84,84,84,84,84,84]
]
def adaptiveFinal : Array (Array Bool) := #[
#[true,true,false,false,true,true,false,false,false,false,false],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,true,true,false,false,false,true,true],
#[false,false,false,false,true,true,false,false,false,true,true],
#[true,true,true,true,true,true,false,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,false,false,false,false,false,false,true],
#[false,false,false,false,false,true,false,false,false,false,true],
#[false,false,false,false,false,true,false,false,false,true,true],
#[false,false,false,false,true,true,false,false,false,true,true],
#[true,false,false,false,true,true,false,false,true,true,true],
#[true,false,false,true,true,true,false,false,true,true,true],
#[true,false,false,true,true,true,false,true,true,true,true],
#[true,false,true,true,true,true,false,true,true,true,true],
#[true,false,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,false,false,false,true,true],
#[false,false,false,true,true,true,false,false,true,true,true],
#[false,false,false,true,true,true,false,false,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,false,false,false,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,false,false,false,false,false,false,false],
#[false,false,false,false,false,false,false,false,false,false,true],
#[false,false,false,false,false,true,false,false,false,false,true],
#[false,false,false,false,false,true,false,false,false,true,true],
#[false,false,false,false,true,true,false,false,false,true,true],
#[true,false,false,false,true,true,false,false,true,true,true],
#[true,false,false,true,true,true,false,false,true,true,true],
#[true,false,false,true,true,true,false,true,true,true,true],
#[true,false,true,true,true,true,false,true,true,true,true],
#[false,true,true,true,true,true,false,false,false,false,false],
#[false,false,false,false,false,false,false,false,false,false,true],
#[false,false,false,false,false,true,false,false,false,true,true],
#[true,false,true,true,true,true,false,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,false,false,true,true,true,false,false,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,false,false,true,true,true,false,false,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,true,true,true,true,true,true,true],
#[true,false,false,true,true,true,true,true,true,true,true],
#[true,false,false,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,false,true,true,true,true,false,true,true,true,true],
#[true,false,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,false,false,false,false,false,false,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,false,true,false,false,false,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true],
#[false,false,false,false,true,true,true,true,true,true,true],
#[true,true,true,true,true,true,false,true,true,true,true],
#[true,true,true,true,true,true,true,true,true,true,true]
]
def adaptive121 : DFA 121 := arrDFA (by decide) adaptiveTr adaptiveFinal 1
theorem adaptive_seed : adaptive121.accepts ⟨[7],some 18⟩ := rfl
theorem adaptive_alias : adaptive121.run adaptive121.start [10,3,15] = adaptive121.run adaptive121.start [15] := by decide +kernel
def qAdaptive (i : Nat) : Nat :=
  if i=0 ∨ i=6 then 10 else if i=1 ∨ i=5 then 3 else if i=2 ∨ i=4 then 15 else 16
theorem adaptive_adm : Admissible 7 qAdaptive := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi he
    have h : i=3 := by omega
    subst i
    decide
theorem adaptive_link : Link ⟨[10,3,15],some 16⟩ ⟨[1,4,9,13],none⟩ :=
  ⟨7,qAdaptive,adaptive_adm,by decide +kernel,by decide +kernel⟩
theorem adaptive_forbidden : ¬ learner54.accepts ⟨[1,4,9,13],none⟩ := by
  intro h
  have hn : learner54.final (learner54.run learner54.start [1,4,9,13]) none = false := by decide +kernel
  exact Bool.false_ne_true (hn.symm.trans h)
theorem adaptive_clash : checkCounter adaptive121 adaptive121 ⟨[1,4,9,13],none⟩
    [.row 24 9,.row 17 44,.row 41 14,.extra] = true := by decide +kernel
theorem adaptive_no_closed : ¬ Closed adaptive121 := by
  intro hc
  have h := checkCounter_sound adaptive121 adaptive121 _ _ adaptive_clash
  exact h.2 ((image_inclusion adaptive121).2 ⟨hc,adaptive_seed⟩ _ h.1)
theorem adaptive_second_conflict {N : Nat} (M : DFA N) (hc : Closed M) (hs : Safe (image M))
    (hseed : M.accepts ⟨[7],some 18⟩) :
    M.run M.start [10,3,15] ≠ M.run M.start [15] := by
  intro he
  have hi := (image_inclusion M).2 ⟨hc,hseed⟩
  have h15 : M.accepts ⟨[15],some 16⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,hseed,seed_actual_link⟩))
  have hx : M.accepts ⟨[10,3,15],some 16⟩ := by
    change M.final (M.run M.start [10,3,15]) (some 16) = true
    rwa [he]
  have hv : M.accepts ⟨[1,4,9,13],none⟩ := hi _ ((exact_image M _).2 (Or.inr ⟨_,hx,adaptive_link⟩))
  exact adaptive_forbidden ((learner_maximal M).1 hs _ hv)
theorem adaptive_no_relabel (M : DFA 121) (hstep : ∀ a q, M.step a q = adaptive121.step a q) :
    checkSparseRepair M = false := by
  have hrun (a : Fin 121) (xs : List Nat) : M.run a xs = adaptive121.run a xs := by
    induction xs generalizing a with
    | nil => rfl
    | cons q qs ih => rw [DFA.run_cons,DFA.run_cons,hstep,ih]
  cases h : checkSparseRepair M with
  | false => rfl
  | true =>
    rw [checkSparseRepair_eq,checkRepair_iff] at h
    have hn := adaptive_second_conflict M h.1 h.2.2 h.2.1
    have hz : M.start = adaptive121.start := Fin.ext rfl
    rw [hrun,hrun,hz] at hn
    exact False.elim (hn adaptive_alias)
#print axioms adaptive_seed
#print axioms adaptive_alias
#print axioms adaptive_adm
#print axioms adaptive_link
#print axioms adaptive_forbidden
#print axioms adaptive_clash
#print axioms adaptive_no_closed
#print axioms adaptive_second_conflict
#print axioms adaptive_no_relabel
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
