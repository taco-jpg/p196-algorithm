import Lean
import P196.CapActualNineTenNineNineFourNineTenPredecessorHistory

/-! Four remaining literal original-history branches. The 286 rank rows are
selected from the previously saved complete inverse graph; no new inverse
search is used. Generic width/projection helpers and rank induction are reused
with attribution. The conclusion preserves the SAME actual predecessor.
It does not exclude any of the four surviving words or solve P196. -/
namespace Actual196SmallNineSingleSourceHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn SevenColumn.Certificate
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "smallNineWidth%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualNineTenNineNineFourNineTenPredecessorHistory
    (`CapActualNineTenNineNineFourNineTenPredecessorHistory ++ n.getId)))

macro "smallNineProjection%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoTwoOneZeroTenOneHighSeventhObstruction
    (`Actual196TwoTwoOneZeroTenOneHighSeventhObstruction ++ n.getId)))

private def ranks : RankTree :=
  (.node 1120397805 [4,15,9,4,2,0,10] 2 (.node 1028433972 [2,16,6,10,6,10,15] 1 (.node 961308624 [1,8,4,8,16,14,14] 0 (.node 961153289 [1,8,3,5,4,9,4] 0 (.node 961152855 [1,8,3,5,3,5,7] 0 (.node 950597567 [1,3,17,5,5,4,17] 0 (.node 950276825 [1,3,14,15,9,14,14] 0 (.node 950276823 [1,3,14,15,9,14,12] 0 (.node 950276822 [1,3,14,15,9,14,11] 0 .empty .empty) .empty) (.node 950276846 [1,3,14,15,9,15,16] 0 .empty .empty)) (.node 950597590 [1,3,17,5,5,6,2] 0 (.node 950597568 [1,3,17,5,5,4,18] 0 .empty .empty) (.node 950597592 [1,3,17,5,5,6,4] 0 .empty .empty))) (.node 961153265 [1,8,3,5,4,7,18] 0 (.node 961152878 [1,8,3,5,3,6,11] 0 (.node 961152877 [1,8,3,5,3,6,10] 0 (.node 961152857 [1,8,3,5,3,5,9] 0 .empty .empty) .empty) (.node 961153264 [1,8,3,5,4,7,17] 0 .empty .empty)) (.node 961153286 [1,8,3,5,4,9,1] 0 (.node 961153285 [1,8,3,5,4,9,0] 0 .empty .empty) (.node 961153287 [1,8,3,5,4,9,2] 0 .empty .empty)))) (.node 961300877 [1,8,4,7,14,6,0] 0 (.node 961300469 [1,8,4,7,13,3,10] 0 (.node 961300448 [1,8,4,7,13,2,8] 0 (.node 961300447 [1,8,4,7,13,2,7] 0 (.node 961300444 [1,8,4,7,13,2,4] 0 .empty .empty) .empty) (.node 961300449 [1,8,4,7,13,2,9] 0 .empty .empty)) (.node 961300471 [1,8,4,7,13,3,12] 0 (.node 961300470 [1,8,4,7,13,3,11] 0 .empty .empty) (.node 961300856 [1,8,4,7,14,4,17] 0 .empty .empty))) (.node 961308236 [1,8,4,8,15,13,6] 0 (.node 961308217 [1,8,4,8,15,12,6] 0 (.node 961308216 [1,8,4,8,15,12,5] 0 (.node 961300878 [1,8,4,7,14,6,1] 0 .empty .empty) .empty) (.node 961308234 [1,8,4,8,15,13,4] 0 .empty .empty)) (.node 961308238 [1,8,4,8,15,13,8] 0 (.node 961308237 [1,8,4,8,15,13,7] 0 .empty .empty) (.node 961308239 [1,8,4,8,15,13,9] 0 .empty .empty))))) (.node 964112467 [1,9,6,18,12,12,8] 0 (.node 964104721 [1,9,6,17,10,3,14] 0 (.node 964104698 [1,9,6,17,10,2,10] 0 (.node 961308646 [1,8,4,8,16,15,17] 0 (.node 961308645 [1,8,4,8,16,15,16] 0 (.node 961308626 [1,8,4,8,16,14,16] 0 .empty .empty) .empty) (.node 961308647 [1,8,4,8,16,15,18] 0 .empty .empty)) (.node 964104719 [1,9,6,17,10,3,12] 0 (.node 964104699 [1,9,6,17,10,2,11] 0 .empty .empty) (.node 964104720 [1,9,6,17,10,3,13] 0 .empty .empty))) (.node 964105129 [1,9,6,17,11,6,4] 0 (.node 964105127 [1,9,6,17,11,6,2] 0 (.node 964105107 [1,9,6,17,11,5,1] 0 (.node 964105106 [1,9,6,17,11,5,0] 0 .empty .empty) .empty) (.node 964105128 [1,9,6,17,11,6,3] 0 .empty .empty)) (.node 964112465 [1,9,6,18,12,12,6] 0 (.node 964112463 [1,9,6,18,12,12,4] 0 .empty .empty) (.node 964112466 [1,9,6,18,12,12,7] 0 .empty .empty)))) (.node 1006551585 [2,7,9,12,0,10,4] 1 (.node 964112875 [1,9,6,18,13,14,17] 0 (.node 964112489 [1,9,6,18,12,13,11] 0 (.node 964112488 [1,9,6,18,12,13,10] 0 (.node 964112468 [1,9,6,18,12,12,9] 0 .empty .empty) .empty) (.node 964112874 [1,9,6,18,13,14,16] 0 .empty .empty)) (.node 964112896 [1,9,6,18,13,16,0] 0 (.node 964112876 [1,9,6,18,13,14,18] 0 .empty .empty) (.node 964112897 [1,9,6,18,13,16,1] 0 .empty .empty))) (.node 1007199934 [2,7,14,11,10,9,16] 1 (.node 1006551633 [2,7,9,12,0,12,14] 1 (.node 1006551590 [2,7,9,12,0,10,9] 1 (.node 1006551587 [2,7,9,12,0,10,6] 1 .empty .empty) .empty) (.node 1007199932 [2,7,14,11,10,9,14] 1 .empty .empty)) (.node 1007199984 [2,7,14,11,10,12,9] 4 (.node 1007199979 [2,7,14,11,10,12,4] 4 .empty .empty) (.node 1028433971 [2,16,6,10,6,10,14] 1 .empty .empty)))))) (.node 1028745152 [2,16,8,17,13,10,13] 1 (.node 1028728858 [2,16,8,15,6,8,2] 1 (.node 1028434832 [2,16,6,10,8,18,1] 1 (.node 1028434788 [2,16,6,10,8,15,14] 1 (.node 1028434015 [2,16,6,10,6,13,1] 1 (.node 1028434014 [2,16,6,10,6,13,0] 1 (.node 1028433975 [2,16,6,10,6,10,18] 1 .empty .empty) .empty) (.node 1028434017 [2,16,6,10,6,13,3] 1 .empty .empty)) (.node 1028434791 [2,16,6,10,8,15,17] 1 (.node 1028434789 [2,16,6,10,8,15,15] 1 .empty .empty) (.node 1028434831 [2,16,6,10,8,18,0] 1 .empty .empty))) (.node 1028728813 [2,16,8,15,6,5,14] 1 (.node 1028434840 [2,16,6,10,8,18,9] 1 (.node 1028434835 [2,16,6,10,8,18,4] 1 (.node 1028434833 [2,16,6,10,8,18,2] 1 .empty .empty) .empty) (.node 1028728808 [2,16,8,15,6,5,9] 1 .empty .empty)) (.node 1028728817 [2,16,8,15,6,5,18] 1 (.node 1028728815 [2,16,8,15,6,5,16] 1 .empty .empty) (.node 1028728857 [2,16,8,15,6,8,1] 1 .empty .empty)))) (.node 1028744333 [2,16,8,17,11,5,11] 1 (.node 1028729634 [2,16,8,15,8,10,18] 0 (.node 1028729630 [2,16,8,15,8,10,14] 1 (.node 1028728860 [2,16,8,15,6,8,4] 1 (.node 1028728859 [2,16,8,15,6,8,3] 1 .empty .empty) .empty) (.node 1028729631 [2,16,8,15,8,10,15] 1 .empty .empty)) (.node 1028729674 [2,16,8,15,8,13,1] 1 (.node 1028729673 [2,16,8,15,8,13,0] 1 .empty .empty) (.node 1028729676 [2,16,8,15,8,13,3] 1 .empty .empty))) (.node 1028744377 [2,16,8,17,11,7,17] 1 (.node 1028744374 [2,16,8,17,11,7,14] 1 (.node 1028744369 [2,16,8,17,11,7,9] 1 (.node 1028744335 [2,16,8,17,11,5,13] 1 .empty .empty) .empty) (.node 1028744376 [2,16,8,17,11,7,16] 1 .empty .empty)) (.node 1028745148 [2,16,8,17,13,10,9] 1 (.node 1028744378 [2,16,8,17,11,7,18] 1 .empty .empty) (.node 1028745149 [2,16,8,17,13,10,10] 1 .empty .empty))))) (.node 1034346329 [2,18,13,17,6,5,9] 1 (.node 1034330861 [2,18,13,15,1,8,7] 1 (.node 1034330817 [2,18,13,15,1,6,1] 1 (.node 1028745193 [2,16,8,17,13,12,16] 1 (.node 1028745192 [2,16,8,17,13,12,15] 1 (.node 1028745191 [2,16,8,17,13,12,14] 1 .empty .empty) .empty) (.node 1028745195 [2,16,8,17,13,12,18] 1 .empty .empty)) (.node 1034330858 [2,18,13,15,1,8,4] 1 (.node 1034330819 [2,18,13,15,1,6,3] 1 .empty .empty) (.node 1034330860 [2,18,13,15,1,8,6] 1 .empty .empty))) (.node 1034331676 [2,18,13,15,3,13,5] 1 (.node 1034331636 [2,18,13,15,3,11,3] 1 (.node 1034331633 [2,18,13,15,3,11,0] 1 (.node 1034330862 [2,18,13,15,1,8,8] 1 .empty .empty) .empty) (.node 1034331675 [2,18,13,15,3,13,4] 1 .empty .empty)) (.node 1034331679 [2,18,13,15,3,13,8] 1 (.node 1034331677 [2,18,13,15,3,13,6] 1 .empty .empty) (.node 1034331680 [2,18,13,15,3,13,9] 1 .empty .empty)))) (.node 1034347152 [2,18,13,17,8,10,15] 1 (.node 1034346379 [2,18,13,17,6,8,2] 1 (.node 1034346338 [2,18,13,17,6,5,18] 1 (.node 1034346336 [2,18,13,17,6,5,16] 1 (.node 1034346334 [2,18,13,17,6,5,14] 1 .empty .empty) .empty) (.node 1034346378 [2,18,13,17,6,8,1] 1 .empty .empty)) (.node 1034346381 [2,18,13,17,6,8,4] 1 (.node 1034346380 [2,18,13,17,6,8,3] 1 .empty .empty) (.node 1034347151 [2,18,13,17,8,10,14] 1 .empty .empty))) (.node 1119749800 [4,15,4,4,12,0,0] 0 (.node 1034347195 [2,18,13,17,8,13,1] 1 (.node 1034347194 [2,18,13,17,8,13,0] 0 (.node 1034347155 [2,18,13,17,8,10,18] 1 .empty .empty) .empty) (.node 1034347197 [2,18,13,17,8,13,3] 1 .empty .empty)) (.node 1119749809 [4,15,4,4,12,0,9] 0 (.node 1119749804 [4,15,4,4,12,0,4] 0 .empty .empty) (.node 1120397804 [4,15,9,4,2,0,9] 2 .empty .empty))))))) (.node 1172346899 [5,17,8,15,18,6,7] 2 (.node 1161264398 [5,12,18,15,3,16,16] 2 (.node 1161233614 [5,12,18,10,13,11,12] 2 (.node 1160644001 [5,12,14,0,14,6,7] 2 (.node 1160643916 [5,12,14,0,14,1,17] 2 (.node 1160643909 [5,12,14,0,14,1,10] 2 (.node 1120397899 [4,15,9,4,2,5,9] 5 (.node 1120397809 [4,15,9,4,2,0,14] 2 .empty .empty) .empty) (.node 1160643911 [5,12,14,0,14,1,12] 2 .empty .empty)) (.node 1160643996 [5,12,14,0,14,6,2] 2 (.node 1160643994 [5,12,14,0,14,6,0] 0 .empty .empty) (.node 1160643998 [5,12,14,0,14,6,4] 2 .empty .empty))) (.node 1160645632 [5,12,14,0,18,16,4] 2 (.node 1160645549 [5,12,14,0,18,11,16] 2 (.node 1160645545 [5,12,14,0,18,11,12] 2 (.node 1160645542 [5,12,14,0,18,11,9] 2 .empty .empty) .empty) (.node 1160645630 [5,12,14,0,18,16,2] 2 .empty .empty)) (.node 1160645637 [5,12,14,0,18,16,9] 2 (.node 1160645634 [5,12,14,0,18,16,6] 2 .empty .empty) (.node 1161233611 [5,12,18,10,13,11,9] 2 .empty .empty)))) (.node 1161235312 [5,12,18,10,18,6,0] 0 (.node 1161233706 [5,12,18,10,13,16,9] 2 (.node 1161233701 [5,12,18,10,13,16,4] 2 (.node 1161233699 [5,12,18,10,13,16,2] 2 (.node 1161233618 [5,12,18,10,13,11,16] 2 .empty .empty) .empty) (.node 1161233703 [5,12,18,10,13,16,6] 2 .empty .empty)) (.node 1161235229 [5,12,18,10,18,1,12] 2 (.node 1161235227 [5,12,18,10,18,1,10] 2 .empty .empty) (.node 1161235234 [5,12,18,10,18,1,17] 1 .empty .empty))) (.node 1161264312 [5,12,18,15,3,12,6] 2 (.node 1161235319 [5,12,18,10,18,6,7] 2 (.node 1161235316 [5,12,18,10,18,6,4] 2 (.node 1161235314 [5,12,18,10,18,6,2] 2 .empty .empty) .empty) (.node 1161264308 [5,12,18,15,3,12,2] 2 .empty .empty)) (.node 1161264394 [5,12,18,15,3,16,12] 2 (.node 1161264391 [5,12,18,15,3,16,9] 2 .empty .empty) (.node 1161264396 [5,12,18,15,3,16,14] 2 .empty .empty))))) (.node 1172315855 [5,17,8,11,8,6,9] 2 (.node 1172314157 [5,17,8,11,3,12,2] 2 (.node 1161266007 [5,12,18,15,8,6,10] 2 (.node 1161265928 [5,12,18,15,8,2,7] 2 (.node 1161265923 [5,12,18,15,8,2,2] 2 (.node 1161265921 [5,12,18,15,8,2,0] 2 .empty .empty) .empty) (.node 1161266006 [5,12,18,15,8,6,9] 2 .empty .empty)) (.node 1161266011 [5,12,18,15,8,6,14] 2 (.node 1161266009 [5,12,18,15,8,6,12] 2 .empty .empty) (.node 1161266014 [5,12,18,15,8,6,17] 2 .empty .empty))) (.node 1172314247 [5,17,8,11,3,16,16] 2 (.node 1172314243 [5,17,8,11,3,16,12] 2 (.node 1172314240 [5,17,8,11,3,16,9] 2 (.node 1172314161 [5,17,8,11,3,12,6] 2 .empty .empty) .empty) (.node 1172314245 [5,17,8,11,3,16,14] 2 .empty .empty)) (.node 1172315772 [5,17,8,11,8,2,2] 2 (.node 1172315770 [5,17,8,11,8,2,0] 0 .empty .empty) (.node 1172315777 [5,17,8,11,8,2,7] 2 .empty .empty)))) (.node 1172345281 [5,17,8,15,13,16,4] 2 (.node 1172345191 [5,17,8,15,13,11,9] 2 (.node 1172315860 [5,17,8,11,8,6,14] 2 (.node 1172315858 [5,17,8,11,8,6,12] 2 (.node 1172315856 [5,17,8,11,8,6,10] 2 .empty .empty) .empty) (.node 1172315863 [5,17,8,11,8,6,17] 2 .empty .empty)) (.node 1172345198 [5,17,8,15,13,11,16] 2 (.node 1172345194 [5,17,8,15,13,11,12] 2 .empty .empty) (.node 1172345279 [5,17,8,15,13,16,2] 2 .empty .empty))) (.node 1172346814 [5,17,8,15,18,1,17] 2 (.node 1172346807 [5,17,8,15,18,1,10] 2 (.node 1172345286 [5,17,8,15,13,16,9] 2 (.node 1172345283 [5,17,8,15,13,16,6] 2 .empty .empty) .empty) (.node 1172346809 [5,17,8,15,18,1,12] 2 .empty .empty)) (.node 1172346894 [5,17,8,15,18,6,2] 1 (.node 1172346892 [5,17,8,15,18,6,0] 0 .empty .empty) (.node 1172346896 [5,17,8,15,18,6,4] 2 .empty .empty)))))) (.node 1426184365 [11,5,18,11,17,4,0] 3 (.node 1426119556 [11,5,18,2,8,13,0] 0 (.node 1424949750 [11,5,9,2,17,4,5] 3 (.node 1424946672 [11,5,9,2,8,13,5] 3 (.node 1424946510 [11,5,9,2,8,4,14] 3 (.node 1424946501 [11,5,9,2,8,4,5] 3 (.node 1424946496 [11,5,9,2,8,4,0] 3 .empty .empty) .empty) (.node 1424946667 [11,5,9,2,8,13,0] 1 .empty .empty)) (.node 1424946681 [11,5,9,2,8,13,14] 3 (.node 1424946676 [11,5,9,2,8,13,9] 3 .empty .empty) (.node 1424949745 [11,5,9,2,17,4,0] 3 .empty .empty))) (.node 1424949930 [11,5,9,2,17,13,14] 3 (.node 1424949921 [11,5,9,2,17,13,5] 3 (.node 1424949916 [11,5,9,2,17,13,0] 0 (.node 1424949759 [11,5,9,2,17,4,14] 3 .empty .empty) .empty) (.node 1424949925 [11,5,9,2,17,13,9] 3 .empty .empty)) (.node 1426119390 [11,5,18,2,8,4,5] 3 (.node 1426119385 [11,5,18,2,8,4,0] 3 .empty .empty) (.node 1426119399 [11,5,18,2,8,4,14] 3 .empty .empty)))) (.node 1426122814 [11,5,18,2,17,13,9] 3 (.node 1426122639 [11,5,18,2,17,4,5] 3 (.node 1426119570 [11,5,18,2,8,13,14] 3 (.node 1426119565 [11,5,18,2,8,13,9] 3 (.node 1426119561 [11,5,18,2,8,13,5] 3 .empty .empty) .empty) (.node 1426122634 [11,5,18,2,17,4,0] 3 .empty .empty)) (.node 1426122805 [11,5,18,2,17,13,0] 1 (.node 1426122648 [11,5,18,2,17,4,14] 2 .empty .empty) (.node 1426122810 [11,5,18,2,17,13,5] 3 .empty .empty))) (.node 1426181287 [11,5,18,11,8,13,0] 3 (.node 1426181121 [11,5,18,11,8,4,5] 3 (.node 1426181116 [11,5,18,11,8,4,0] 0 (.node 1426122819 [11,5,18,2,17,13,14] 3 .empty .empty) .empty) (.node 1426181130 [11,5,18,11,8,4,14] 3 .empty .empty)) (.node 1426181296 [11,5,18,11,8,13,9] 3 (.node 1426181292 [11,5,18,11,8,13,5] 3 .empty .empty) (.node 1426181301 [11,5,18,11,8,13,14] 3 .empty .empty))))) (.node 1448407701 [11,14,18,2,17,13,5] 3 (.node 1448404290 [11,14,18,2,8,4,14] 3 (.node 1426184545 [11,5,18,11,17,13,9] 3 (.node 1426184536 [11,5,18,11,17,13,0] 3 (.node 1426184379 [11,5,18,11,17,4,14] 3 (.node 1426184370 [11,5,18,11,17,4,5] 3 .empty .empty) .empty) (.node 1426184541 [11,5,18,11,17,13,5] 3 .empty .empty)) (.node 1448404276 [11,14,18,2,8,4,0] 0 (.node 1426184550 [11,5,18,11,17,13,14] 3 .empty .empty) (.node 1448404281 [11,14,18,2,8,4,5] 3 .empty .empty))) (.node 1448407525 [11,14,18,2,17,4,0] 1 (.node 1448404456 [11,14,18,2,8,13,9] 3 (.node 1448404452 [11,14,18,2,8,13,5] 3 (.node 1448404447 [11,14,18,2,8,13,0] 3 .empty .empty) .empty) (.node 1448404461 [11,14,18,2,8,13,14] 3 .empty .empty)) (.node 1448407539 [11,14,18,2,17,4,14] 3 (.node 1448407530 [11,14,18,2,17,4,5] 3 .empty .empty) (.node 1448407696 [11,14,18,2,17,13,0] 3 .empty .empty)))) (.node 1448466192 [11,14,18,11,8,13,14] 3 (.node 1448466021 [11,14,18,11,8,4,14] 3 (.node 1448466007 [11,14,18,11,8,4,0] 3 (.node 1448407710 [11,14,18,2,17,13,14] 3 (.node 1448407705 [11,14,18,2,17,13,9] 3 .empty .empty) .empty) (.node 1448466012 [11,14,18,11,8,4,5] 3 .empty .empty)) (.node 1448466183 [11,14,18,11,8,13,5] 3 (.node 1448466178 [11,14,18,11,8,13,0] 0 .empty .empty) (.node 1448466187 [11,14,18,11,8,13,9] 3 .empty .empty))) (.node 1448469427 [11,14,18,11,17,13,0] 1 (.node 1448469261 [11,14,18,11,17,4,5] 3 (.node 1448469256 [11,14,18,11,17,4,0] 3 .empty .empty) (.node 1448469270 [11,14,18,11,17,4,14] 3 .empty .empty)) (.node 1448469436 [11,14,18,11,17,13,9] 3 (.node 1448469432 [11,14,18,11,17,13,5] 2 .empty .empty) (.node 1448469441 [11,14,18,11,17,13,14] 3 .empty .empty))))))))

private theorem checked_fast : CheckedRows ranks fastPrefixPredecessors := by
  unfold CheckedRows
  decide +kernel

private theorem breaks_reflection :
    ranks.All (fun p _ =>
      p.getD 0 0≠p.getD 6 0 ∨ p.getD 1 0≠p.getD 5 0 ∨ p.getD 2 0≠p.getD 4 0) := by
  decide +kernel

private theorem ranked_actual_impossible :
    ∀ (r : Nat) (p : List Nat), lookup ranks p=some r →
      ∀ (t L : Nat) (d : Nat → Nat), 7≤L →
        Canonical (orbit 196 t) d L →
        wordPrefix (columnSum d L) 7=p → False := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro p hr t L d hL hd hp
    have hbad := lookup_all breaks_reflection hr
    have hL8 := (smallNineWidth% actual_seven_nonreflection_width)
      t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,hmem⟩ :=
      (smallNineProjection% same_actual_seven_predecessor) t L d p hL8 hd hp
    obtain ⟨s,hs,hlt⟩ := checkedRows_closed checked_fast hr hmem
    exact ih s hlt (wordPrefix (columnSum e K) 7) hs (t-1) K e hK he rfl

def SmallNinePairs : List (List Nat × List Nat) :=
  [([9,10,9,9,4,1,0],[4,15,9,9,1,10,9]),
  ([9,10,9,9,4,1,9],[4,15,9,9,1,10,14]),
  ([9,10,9,9,4,1,18],[4,15,9,9,1,10,18]),
  ([9,10,9,9,4,10,18],[4,15,9,9,1,15,8])]

private theorem checked_target_widths :
    SmallNinePairs.all (fun ps =>
      decide (ps.1.getD 0 0≠ps.1.getD 6 0 ∨
        ps.1.getD 1 0≠ps.1.getD 5 0 ∨ ps.1.getD 2 0≠ps.1.getD 4 0))=true := by
  decide +kernel

private theorem checked_source_heads :
    SmallNinePairs.all (fun ps => decide (ps.2.getD 0 0=4))=true := by
  decide +kernel

private theorem checked_partitions :
    SmallNinePairs.all (fun ps =>
      (fastPrefixPredecessors ps.1).all
        (fun q => (lookup ranks q).isSome || decide (q=ps.2)))=true := by
  decide +kernel

def SmallNineSingleSourceHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∀ (p s : List Nat), (p,s)∈SmallNinePairs →
    wordPrefix (columnSum d L) 7=p →
    8≤L ∧ ∃ e K,
      Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ 7≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 7=s ∧
      LongCompatible p s ∧
      forwardPrefix s (DecimalDigits.carry (columnSum e K) (K-7))=p

theorem actual_small_nine_single_source
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L) :
    SmallNineSingleSourceHistory t L d := by
  intro p s hpair hp
  have hbad : p.getD 0 0≠p.getD 6 0 ∨
      p.getD 1 0≠p.getD 5 0 ∨ p.getD 2 0≠p.getD 4 0 :=
    of_decide_eq_true (List.all_eq_true.mp checked_target_widths (p,s) hpair)
  have hs0 : s.getD 0 0=4 :=
    of_decide_eq_true (List.all_eq_true.mp checked_source_heads (p,s) hpair)
  have hL8 := (smallNineWidth% actual_seven_nonreflection_width) t L d p hL hd hp hbad
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 7≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 7=p := by
    have hsame : wordPrefix (nextColumns q K) 7=wordPrefix (columnSum d L) 7 := by
      change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
        nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,nextColumns q K 6]=
        [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6]
      rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
        hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),hmap 6 (by omega)]
    exact hsame.trans hp
  have hm := actual_mem_prefixPredecessors q K 7 ha (by decide) hK
  rw [hcols] at hm
  have hfast := fastPrefixPredecessors_mem_iff.mpr hm
  have hrow := List.all_eq_true.mp checked_partitions (p,s) hpair
  have hpart := List.all_eq_true.mp hrow (wordPrefix q 7) hfast
  have hkeep : wordPrefix q 7=s := by
    cases hr : lookup ranks (wordPrefix q 7) with
    | none => simpa [hr] using hpart
    | some r =>
      exact False.elim (ranked_actual_impossible r (wordPrefix q 7) hr
        (t-1) K e hK he rfl)
  have hzero : q 0=4 := by
    have h := congrArg (fun xs : List Nat => xs.getD 0 0) hkeep
    change q 0=s.getD 0 0 at h
    exact h.trans hs0
  have href := ha.2.2.2.1 0 (by omega)
  have hlast : q (K-1)=4 := by
    simpa only [Nat.sub_zero,hzero] using href.symm
  have hcarryBound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hmode : DecimalDigits.carry q K=0 := by
    calc
      DecimalDigits.carry q K=DecimalDigits.carry q ((K-1)+1) :=
        congrArg (DecimalDigits.carry q) (by omega)
      _=(q (K-1)+DecimalDigits.carry q (K-1))/10 := rfl
      _=0 := by omega
  have hKL : K=L := by
    simpa only [nextWidth,hmode,if_true] using hw
  have hcompat := actual_longCompatible q K 7 ha (by decide) hK
  rw [hcols,hkeep] at hcompat
  have hforward := actual_forwardPrefix q K 7 ha hK
  rw [hcols,hkeep] at hforward
  exact ⟨hL8,e,K,he,by omega,hK,hw,hmap,hmode,hKL,hkeep,hcompat,hforward⟩

end Actual196SmallNineSingleSourceHistory

#print axioms Actual196SmallNineSingleSourceHistory.actual_small_nine_single_source
