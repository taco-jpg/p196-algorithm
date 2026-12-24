import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthCountSplit
open NeutralNineCap.TransparentThirdCertificate NeutralNineCap.TransparentFourthRanks
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def countPair (a x : Nat) : Nat := ((List.range 19).filter (fun w => keep1 a x && outScore a x w == 5 && inScore a x w == 5)).length
def countRow (a : Nat) : Nat := ((List.range 19).map (countPair a)).sum
theorem range19 : List.range 19 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by decide
end NeutralNineCap.TransparentFourthCountSplit
