import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Agent104P620Witness.FastInverse

/-! SOURCE_ONLY_UNCOMPILED: proof-only fast-check successor.
The unchanged196-node tree 和142 roots use the saved complete certificate.
Ordinary decide checks private rows with fastPrefixPredecessors. Existing
membership equivalence 和 complete-enumeration transport recover the full
relation. Public types, tree, roots, 和 audit remain unchanged.
The three original D roots remain unresolved. -/
namespace P196.Direct196Nongrowth.D17NewDependentRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
  (RankTree.node 3182943 [5,8,1,0,6] 2
  (RankTree.node 2832768 [2,14,0,0,1] 1
  (RankTree.node 2654845 [1,7,1,2,13] 0
  (RankTree.node 2647481 [1,5,18,14,2] 0
  (RankTree.node 2647438 [1,5,18,11,16] 0
  (RankTree.node 2647434 [1,5,18,11,12] 0
  (RankTree.node 2647049 [1,5,17,10,7] 0
  (RankTree.node 2610592 [1,0,11,10,11] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2647050 [1,5,17,10,8] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2647437 [1,5,18,11,15] 0
  (RankTree.node 2647435 [1,5,18,11,13] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2647457 [1,5,18,12,16] 0
  (RankTree.node 2647456 [1,5,18,12,15] 0
  (RankTree.node 2647440 [1,5,18,11,18] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2647459 [1,5,18,12,18] 0
  (RankTree.node 2647458 [1,5,18,12,17] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 2654439 [1,7,0,0,6] 0
  (RankTree.node 2654434 [1,7,0,0,1] 0
  (RankTree.node 2654433 [1,7,0,0,0] 0
  (RankTree.node 2647482 [1,5,18,14,3] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2654437 [1,7,0,0,4] 0
  (RankTree.node 2654436 [1,7,0,0,3] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2654841 [1,7,1,2,9] 0
  (RankTree.node 2654458 [1,7,0,1,6] 0
  (RankTree.node 2654457 [1,7,0,1,5] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2654843 [1,7,1,2,11] 0
  (RankTree.node 2654842 [1,7,1,2,10] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 2818410 [2,11,17,4,7] 1
  (RankTree.node 2654867 [1,7,1,3,16] 0
  (RankTree.node 2654864 [1,7,1,3,13] 0
  (RankTree.node 2654848 [1,7,1,2,16] 0
  (RankTree.node 2654846 [1,7,1,2,14] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2654849 [1,7,1,2,17] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2654866 [1,7,1,3,15] 0
  (RankTree.node 2654865 [1,7,1,3,14] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2817642 [2,11,15,1,18] 1
  (RankTree.node 2817640 [2,11,15,1,16] 1
  (RankTree.node 2744725 [2,1,3,2,4] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2818409 [2,11,17,4,6] 1
  (RankTree.node 2818408 [2,11,17,4,5] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 2818454 [2,11,17,6,13] 1
  (RankTree.node 2818416 [2,11,17,4,13] 1
  (RankTree.node 2818414 [2,11,17,4,11] 1
  (RankTree.node 2818411 [2,11,17,4,8] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2818453 [2,11,17,6,12] 1
  (RankTree.node 2818420 [2,11,17,4,17] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2818503 [2,11,17,9,5] 1
  (RankTree.node 2818459 [2,11,17,6,18] 1
  (RankTree.node 2818457 [2,11,17,6,16] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2832767 [2,14,0,0,0] 1
  (RankTree.node 2818505 [2,11,17,9,7] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 3153879 [5,3,15,9,12] 2
  (RankTree.node 2833593 [2,14,2,5,9] 1
  (RankTree.node 2833583 [2,14,2,4,18] 1
  (RankTree.node 2832779 [2,14,0,0,12] 1
  (RankTree.node 2832773 [2,14,0,0,6] 1
  (RankTree.node 2832770 [2,14,0,0,3] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2832775 [2,14,0,0,8] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2832818 [2,14,0,2,13] 1
  (RankTree.node 2832816 [2,14,0,2,11] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2833587 [2,14,2,5,3] 1
  (RankTree.node 2833586 [2,14,2,5,2] 1
  (RankTree.node 2833584 [2,14,2,5,0] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2833592 [2,14,2,5,8] 1
  (RankTree.node 2833590 [2,14,2,5,6] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 2833635 [2,14,2,7,13] 1
  (RankTree.node 2833629 [2,14,2,7,7] 1
  (RankTree.node 2833598 [2,14,2,5,14] 1
  (RankTree.node 2833596 [2,14,2,5,12] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2833633 [2,14,2,7,11] 1
  (RankTree.node 2833630 [2,14,2,7,8] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3152341 [5,3,11,4,13] 2
  (RankTree.node 3152340 [5,3,11,4,12] 2
  (RankTree.node 3013352 [4,2,6,4,9] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3153878 [5,3,15,9,11] 2
  (RankTree.node 3152345 [5,3,11,4,17] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 3153975 [5,3,15,14,13] 2
  (RankTree.node 3153893 [5,3,15,10,7] 2
  (RankTree.node 3153888 [5,3,15,10,2] 2
  (RankTree.node 3153883 [5,3,15,9,16] 2
  (RankTree.node 3153882 [5,3,15,9,15] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3153892 [5,3,15,10,6] 2
  (RankTree.node 3153889 [5,3,15,10,3] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3153968 [5,3,15,14,6] 2
  (RankTree.node 3153967 [5,3,15,14,5] 2
  (RankTree.node 3153900 [5,3,15,10,14] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3153974 [5,3,15,14,12] 2
  (RankTree.node 3153969 [5,3,15,14,7] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3159103 [5,4,10,18,11] 0
  (RankTree.node 3159016 [5,4,10,14,0] 0
  (RankTree.node 3153979 [5,3,15,14,17] 2
  (RankTree.node 3153978 [5,3,15,14,16] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3159102 [5,4,10,18,10] 0
  (RankTree.node 3159054 [5,4,10,16,0] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3182938 [5,8,1,0,1] 2
  (RankTree.node 3159108 [5,4,10,18,16] 0
  (RankTree.node 3159107 [5,4,10,18,15] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3182940 [5,8,1,0,3] 2
  (RankTree.node 3182939 [5,8,1,0,2] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))))
  (RankTree.node 3841756 [10,9,1,18,13] 1
  (RankTree.node 3828249 [10,7,2,10,15] 3
  (RankTree.node 3184662 [5,8,5,14,15] 2
  (RankTree.node 3183035 [5,8,1,5,3] 2
  (RankTree.node 3182954 [5,8,1,0,17] 2
  (RankTree.node 3182949 [5,8,1,0,12] 2
  (RankTree.node 3182944 [5,8,1,0,7] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3182950 [5,8,1,0,13] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3183034 [5,8,1,5,2] 2
  (RankTree.node 3182960 [5,8,1,1,4] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3184576 [5,8,5,10,5] 2
  (RankTree.node 3184572 [5,8,5,10,1] 2
  (RankTree.node 3183039 [5,8,1,5,7] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3184594 [5,8,5,11,4] 2
  (RankTree.node 3184577 [5,8,5,10,6] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3184673 [5,8,5,15,7] 2
  (RankTree.node 3184668 [5,8,5,15,2] 2
  (RankTree.node 3184664 [5,8,5,14,17] 2
  (RankTree.node 3184663 [5,8,5,14,16] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3184672 [5,8,5,15,6] 2
  (RankTree.node 3184669 [5,8,5,15,3] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3828240 [10,7,2,10,6] 3
  (RankTree.node 3828239 [10,7,2,10,5] 3
  (RankTree.node 3431570 [7,6,5,13,18] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3828248 [10,7,2,10,14] 3
  (RankTree.node 3828241 [10,7,2,10,7] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 3831326 [10,7,11,1,14] 3
  (RankTree.node 3831306 [10,7,11,0,13] 3
  (RankTree.node 3831298 [10,7,11,0,5] 3
  (RankTree.node 3831297 [10,7,11,0,4] 3
  (RankTree.node 3831296 [10,7,11,0,3] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3831305 [10,7,11,0,12] 3
  (RankTree.node 3831299 [10,7,11,0,6] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3831318 [10,7,11,1,6] 3
  (RankTree.node 3831317 [10,7,11,1,5] 3
  (RankTree.node 3831307 [10,7,11,0,14] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3831320 [10,7,11,1,8] 3
  (RankTree.node 3831319 [10,7,11,1,7] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3841650 [10,9,1,13,2] 1
  (RankTree.node 3831488 [10,7,11,10,5] 3
  (RankTree.node 3831328 [10,7,11,1,16] 3
  (RankTree.node 3831327 [10,7,11,1,15] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3841649 [10,9,1,13,1] 1
  (RankTree.node 3841574 [10,9,1,9,2] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3841747 [10,9,1,18,4] 1
  (RankTree.node 3841746 [10,9,1,18,3] 1
  (RankTree.node 3841745 [10,9,1,18,2] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3841755 [10,9,1,18,12] 1
  (RankTree.node 3841754 [10,9,1,18,11] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 3893219 [10,16,11,10,5] 3
  (RankTree.node 3889809 [10,16,2,1,15] 3
  (RankTree.node 3889789 [10,16,2,0,14] 3
  (RankTree.node 3889781 [10,16,2,0,6] 3
  (RankTree.node 3889779 [10,16,2,0,4] 3
  (RankTree.node 3889778 [10,16,2,0,3] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3889780 [10,16,2,0,5] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3889788 [10,16,2,0,13] 3
  (RankTree.node 3889787 [10,16,2,0,12] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3889800 [10,16,2,1,6] 3
  (RankTree.node 3889799 [10,16,2,1,5] 3
  (RankTree.node 3889790 [10,16,2,0,15] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3889808 [10,16,2,1,14] 3
  (RankTree.node 3889801 [10,16,2,1,7] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3889980 [10,16,2,10,15] 3
  (RankTree.node 3889971 [10,16,2,10,6] 3
  (RankTree.node 3889970 [10,16,2,10,5] 3
  (RankTree.node 3889822 [10,16,2,2,9] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3889979 [10,16,2,10,14] 3
  (RankTree.node 3889972 [10,16,2,10,7] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3893036 [10,16,11,0,12] 3
  (RankTree.node 3893028 [10,16,11,0,4] 3
  (RankTree.node 3893027 [10,16,11,0,3] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3893038 [10,16,11,0,14] 3
  (RankTree.node 3893037 [10,16,11,0,13] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 4036176 [11,18,8,10,6] 0
  (RankTree.node 3893230 [10,16,11,10,16] 3
  (RankTree.node 3893222 [10,16,11,10,8] 3
  (RankTree.node 3893221 [10,16,11,10,7] 3
  (RankTree.node 3893220 [10,16,11,10,6] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3893229 [10,16,11,10,15] 3
  (RankTree.node 3893228 [10,16,11,10,14] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4036012 [11,18,8,1,13] 0
  (RankTree.node 4036005 [11,18,8,1,6] 0
  (RankTree.node 4036003 [11,18,8,1,4] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4036174 [11,18,8,10,4] 0
  (RankTree.node 4036014 [11,18,8,1,15] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 4039263 [11,18,17,1,15] 0
  (RankTree.node 4039252 [11,18,17,1,4] 0
  (RankTree.node 4036185 [11,18,8,10,15] 0
  (RankTree.node 4036183 [11,18,8,10,13] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4039261 [11,18,17,1,13] 0
  (RankTree.node 4039254 [11,18,17,1,6] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4039432 [11,18,17,10,13] 0
  (RankTree.node 4039425 [11,18,17,10,6] 0
  (RankTree.node 4039423 [11,18,17,10,4] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4387023 [14,12,11,7,18] 1
  (RankTree.node 4039434 [11,18,17,10,15] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))))

-- Diagnostic declaration boundary; no proof change.
#check rankTree

def cutRoots : List Word :=
  [[10,9,1,13,1],
   [10,9,1,13,2],
   [10,9,1,18,3],
   [10,9,1,18,4],
   [10,9,1,18,12],
   [10,9,1,18,11],
   [10,9,1,9,2],
   [10,9,1,18,2],
   [10,9,1,18,13],
   [2,11,17,4,5],
   [2,11,17,4,6],
   [2,11,17,9,5],
   [2,11,17,4,7],
   [2,11,17,4,8],
   [2,11,17,9,7],
   [2,11,17,6,12],
   [2,14,0,0,0],
   [2,14,0,0,1],
   [2,14,0,0,3],
   [2,14,2,5,0],
   [2,14,2,5,2],
   [2,14,2,5,3],
   [2,14,2,4,18],
   [2,14,2,5,9],
   [14,12,11,7,18],
   [2,14,2,7,7],
   [2,11,17,4,17],
   [2,14,0,0,12],
   [2,14,2,5,12],
   [2,14,2,5,8],
   [2,14,2,5,14],
   [2,11,17,6,13],
   [2,14,2,7,8],
   [2,11,15,1,16],
   [2,11,15,1,18],
   [2,11,17,4,11],
   [2,11,17,4,13],
   [2,11,17,6,16],
   [2,11,17,6,18],
   [2,14,0,0,6],
   [2,14,0,0,8],
   [2,14,0,2,11],
   [2,14,0,2,13],
   [2,14,2,5,6],
   [2,14,2,7,11],
   [2,14,2,7,13],
   [1,0,11,10,11],
   [5,3,15,9,11],
   [5,3,15,9,12],
   [5,3,15,9,15],
   [5,3,15,9,16],
   [5,3,15,14,5],
   [5,8,1,0,1],
   [5,8,1,0,2],
   [5,8,1,0,3],
   [5,8,1,0,6],
   [5,8,1,0,7],
   [5,8,5,10,1],
   [5,8,5,10,5],
   [5,8,5,10,6],
   [5,8,5,14,15],
   [5,3,15,10,14],
   [5,8,1,1,4],
   [5,8,5,11,4],
   [5,3,15,14,6],
   [5,3,15,14,7],
   [5,8,5,14,16],
   [5,8,5,14,17],
   [5,3,11,4,12],
   [5,3,11,4,13],
   [5,3,11,4,17],
   [5,3,15,10,2],
   [5,3,15,10,3],
   [5,3,15,10,6],
   [5,3,15,10,7],
   [5,3,15,14,12],
   [5,3,15,14,13],
   [5,3,15,14,16],
   [5,3,15,14,17],
   [5,8,1,0,12],
   [5,8,1,0,13],
   [5,8,1,0,17],
   [5,8,1,5,2],
   [5,8,1,5,3],
   [5,8,1,5,7],
   [5,8,5,15,2],
   [5,8,5,15,3],
   [5,8,5,15,6],
   [5,8,5,15,7],
   [2,1,3,2,4],
   [10,7,11,0,3],
   [10,7,11,0,4],
   [10,7,11,0,5],
   [10,7,11,0,6],
   [10,7,11,0,12],
   [10,7,11,0,13],
   [10,7,11,0,14],
   [10,16,2,0,3],
   [10,16,2,0,4],
   [10,16,2,0,5],
   [10,16,2,0,6],
   [10,16,2,0,12],
   [10,16,2,0,13],
   [10,16,2,0,14],
   [10,16,2,0,15],
   [10,16,11,0,3],
   [10,16,11,0,4],
   [10,16,11,0,12],
   [10,16,11,0,13],
   [10,16,11,0,14],
   [10,16,2,2,9],
   [10,7,2,10,5],
   [10,7,2,10,6],
   [10,7,2,10,7],
   [10,7,2,10,14],
   [10,7,2,10,15],
   [10,7,11,1,5],
   [10,7,11,1,6],
   [10,7,11,1,8],
   [10,7,11,1,7],
   [10,7,11,1,14],
   [10,7,11,1,15],
   [10,7,11,1,16],
   [10,7,11,10,5],
   [10,16,2,1,5],
   [10,16,2,1,6],
   [10,16,2,1,7],
   [10,16,2,1,14],
   [10,16,2,1,15],
   [10,16,2,10,5],
   [10,16,2,10,6],
   [10,16,2,10,7],
   [10,16,2,10,14],
   [10,16,2,10,15],
   [10,16,11,10,5],
   [10,16,11,10,6],
   [10,16,11,10,8],
   [10,16,11,10,7],
   [10,16,11,10,14],
   [10,16,11,10,15],
   [10,16,11,10,16],
   [4,2,6,4,9]]

-- Diagnostic declaration boundary; no proof change.
#check cutRoots

private theorem row_000 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,0,11,10,11] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_000

private theorem row_001 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,17,10,7] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_001

private theorem row_002 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,17,10,8] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_002

private theorem row_003 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,11,12] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_003

private theorem row_004 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,11,13] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_004

private theorem row_005 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,11,15] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_005

private theorem row_006 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,11,16] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_006

private theorem row_007 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,11,18] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_007

private theorem row_008 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,12,15] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_008

private theorem row_009 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,12,16] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_009

private theorem row_010 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,12,17] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_010

private theorem row_011 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,12,18] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_011

private theorem row_012 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,14,2] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_012

private theorem row_013 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,18,14,3] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_013

private theorem row_014 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,0,0,0] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_014

private theorem row_015 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,0,0,1] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_015

private theorem row_016 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,0,0,3] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_016

private theorem row_017 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,0,0,4] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_017

private theorem row_018 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,0,0,6] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_018

private theorem row_019 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,0,1,5] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_019

private theorem row_020 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,0,1,6] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_020

private theorem row_021 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,2,9] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_021

private theorem row_022 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,2,10] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_022

private theorem row_023 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,2,11] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_023

private theorem row_024 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,2,13] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_024

private theorem row_025 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,2,14] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_025

private theorem row_026 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,2,16] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_026

private theorem row_027 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,2,17] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_027

private theorem row_028 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,3,13] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_028

private theorem row_029 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,3,14] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_029

private theorem row_030 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,3,15] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_030

private theorem row_031 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,7,1,3,16] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_031

private theorem row_032 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,1,3,2,4] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_032

private theorem row_033 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,15,1,16] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_033

private theorem row_034 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,15,1,18] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_034

private theorem row_035 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,4,5] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_035

private theorem row_036 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,4,6] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_036

private theorem row_037 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,4,7] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_037

private theorem row_038 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,4,8] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_038

private theorem row_039 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,4,11] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_039

private theorem row_040 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,4,13] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_040

private theorem row_041 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,4,17] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_041

private theorem row_042 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,6,12] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_042

private theorem row_043 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,6,13] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_043

private theorem row_044 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,6,16] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_044

private theorem row_045 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,6,18] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_045

private theorem row_046 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,9,5] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_046

private theorem row_047 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,11,17,9,7] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_047

private theorem row_048 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,0,0,0] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_048

private theorem row_049 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,0,0,1] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_049

private theorem row_050 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,0,0,3] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_050

private theorem row_051 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,0,0,6] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_051

private theorem row_052 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,0,0,8] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_052

private theorem row_053 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,0,0,12] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_053

private theorem row_054 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,0,2,11] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_054

private theorem row_055 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,0,2,13] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_055

private theorem row_056 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,4,18] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_056

private theorem row_057 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,5,0] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_057

private theorem row_058 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,5,2] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_058

private theorem row_059 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,5,3] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_059

private theorem row_060 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,5,6] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_060

private theorem row_061 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,5,8] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_061

private theorem row_062 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,5,9] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_062

private theorem row_063 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,5,12] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_063

private theorem row_064 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,5,14] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_064

private theorem row_065 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,7,7] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_065

private theorem row_066 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,7,8] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_066

private theorem row_067 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,7,11] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_067

private theorem row_068 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,14,2,7,13] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_068

private theorem row_069 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [4,2,6,4,9] 4 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_069

private theorem row_070 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,11,4,12] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_070

private theorem row_071 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,11,4,13] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_071

private theorem row_072 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,11,4,17] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_072

private theorem row_073 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,9,11] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_073

private theorem row_074 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,9,12] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_074

private theorem row_075 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,9,15] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_075

private theorem row_076 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,9,16] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_076

private theorem row_077 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,10,2] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_077

private theorem row_078 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,10,3] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_078

private theorem row_079 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,10,6] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_079

private theorem row_080 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,10,7] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_080

private theorem row_081 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,10,14] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_081

private theorem row_082 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,14,5] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_082

private theorem row_083 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,14,6] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_083

private theorem row_084 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,14,7] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_084

private theorem row_085 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,14,12] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_085

private theorem row_086 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,14,13] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_086

private theorem row_087 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,14,16] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_087

private theorem row_088 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,3,15,14,17] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_088

private theorem row_089 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,4,10,14,0] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_089

private theorem row_090 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,4,10,16,0] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_090

private theorem row_091 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,4,10,18,10] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_091

private theorem row_092 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,4,10,18,11] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_092

private theorem row_093 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,4,10,18,15] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_093

private theorem row_094 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,4,10,18,16] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_094

private theorem row_095 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,0,1] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_095

private theorem row_096 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,0,2] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_096

private theorem row_097 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,0,3] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_097

private theorem row_098 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,0,6] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_098

private theorem row_099 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,0,7] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_099

private theorem row_100 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,0,12] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_100

private theorem row_101 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,0,13] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_101

private theorem row_102 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,0,17] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_102

private theorem row_103 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,1,4] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_103

private theorem row_104 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,5,2] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_104

private theorem row_105 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,5,3] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_105

private theorem row_106 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,1,5,7] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_106

private theorem row_107 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,10,1] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_107

private theorem row_108 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,10,5] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_108

private theorem row_109 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,10,6] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_109

private theorem row_110 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,11,4] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_110

private theorem row_111 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,14,15] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_111

private theorem row_112 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,14,16] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_112

private theorem row_113 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,14,17] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_113

private theorem row_114 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,15,2] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_114

private theorem row_115 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,15,3] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_115

private theorem row_116 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,15,6] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_116

private theorem row_117 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,8,5,15,7] 2 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_117

private theorem row_118 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [7,6,5,13,18] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_118

private theorem row_119 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,2,10,5] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_119

private theorem row_120 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,2,10,6] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_120

private theorem row_121 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,2,10,7] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_121

private theorem row_122 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,2,10,14] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_122

private theorem row_123 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,2,10,15] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_123

private theorem row_124 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,0,3] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_124

private theorem row_125 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,0,4] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_125

private theorem row_126 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,0,5] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_126

private theorem row_127 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,0,6] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_127

private theorem row_128 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,0,12] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_128

private theorem row_129 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,0,13] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_129

private theorem row_130 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,0,14] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_130

private theorem row_131 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,1,5] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_131

private theorem row_132 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,1,6] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_132

private theorem row_133 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,1,7] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_133

private theorem row_134 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,1,8] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_134

private theorem row_135 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,1,14] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_135

private theorem row_136 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,1,15] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_136

private theorem row_137 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,1,16] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_137

private theorem row_138 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,7,11,10,5] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_138

private theorem row_139 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,1,9,2] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_139

private theorem row_140 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,1,13,1] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_140

private theorem row_141 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,1,13,2] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_141

private theorem row_142 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,1,18,2] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_142

private theorem row_143 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,1,18,3] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_143

private theorem row_144 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,1,18,4] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_144

private theorem row_145 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,1,18,11] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_145

private theorem row_146 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,1,18,12] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_146

private theorem row_147 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,9,1,18,13] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_147

private theorem row_148 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,0,3] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_148

private theorem row_149 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,0,4] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_149

private theorem row_150 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,0,5] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_150

private theorem row_151 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,0,6] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_151

private theorem row_152 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,0,12] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_152

private theorem row_153 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,0,13] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_153

private theorem row_154 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,0,14] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_154

private theorem row_155 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,0,15] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_155

private theorem row_156 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,1,5] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_156

private theorem row_157 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,1,6] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_157

private theorem row_158 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,1,7] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_158

private theorem row_159 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,1,14] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_159

private theorem row_160 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,1,15] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_160

private theorem row_161 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,2,9] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_161

private theorem row_162 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,10,5] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_162

private theorem row_163 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,10,6] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_163

private theorem row_164 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,10,7] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_164

private theorem row_165 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,10,14] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_165

private theorem row_166 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,2,10,15] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_166

private theorem row_167 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,0,3] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_167

private theorem row_168 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,0,4] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_168

private theorem row_169 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,0,12] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_169

private theorem row_170 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,0,13] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_170

private theorem row_171 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,0,14] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_171

private theorem row_172 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,10,5] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_172

private theorem row_173 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,10,6] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_173

private theorem row_174 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,10,7] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_174

private theorem row_175 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,10,8] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_175

private theorem row_176 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,10,14] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_176

private theorem row_177 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,10,15] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_177

private theorem row_178 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [10,16,11,10,16] 3 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_178

private theorem row_179 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,8,1,4] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_179

private theorem row_180 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,8,1,6] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_180

private theorem row_181 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,8,1,13] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_181

private theorem row_182 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,8,1,15] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_182

private theorem row_183 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,8,10,4] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_183

private theorem row_184 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,8,10,6] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_184

private theorem row_185 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,8,10,13] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_185

private theorem row_186 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,8,10,15] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_186

private theorem row_187 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,17,1,4] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_187

private theorem row_188 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,17,1,6] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_188

private theorem row_189 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,17,1,13] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_189

private theorem row_190 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,17,1,15] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_190

private theorem row_191 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,17,10,4] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_191

private theorem row_192 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,17,10,6] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_192

private theorem row_193 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,17,10,13] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_193

private theorem row_194 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [11,18,17,10,15] 0 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_194

private theorem row_195 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [14,12,11,7,18] 1 = true := by
  decide +kernel

-- Diagnostic declaration boundary; no proof change.
#check row_195

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  have hFast : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
    exact ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, row_000, True.intro⟩, row_001, ⟨True.intro, row_002, True.intro⟩⟩, row_003, ⟨⟨True.intro, row_004, True.intro⟩, row_005, True.intro⟩⟩, row_006, ⟨⟨⟨True.intro, row_007, True.intro⟩, row_008, True.intro⟩, row_009, ⟨⟨True.intro, row_010, True.intro⟩, row_011, True.intro⟩⟩⟩, row_012, ⟨⟨⟨⟨True.intro, row_013, True.intro⟩, row_014, True.intro⟩, row_015, ⟨⟨True.intro, row_016, True.intro⟩, row_017, True.intro⟩⟩, row_018, ⟨⟨⟨True.intro, row_019, True.intro⟩, row_020, True.intro⟩, row_021, ⟨⟨True.intro, row_022, True.intro⟩, row_023, True.intro⟩⟩⟩⟩, row_024, ⟨⟨⟨⟨⟨True.intro, row_025, True.intro⟩, row_026, ⟨True.intro, row_027, True.intro⟩⟩, row_028, ⟨⟨True.intro, row_029, True.intro⟩, row_030, True.intro⟩⟩, row_031, ⟨⟨⟨True.intro, row_032, True.intro⟩, row_033, True.intro⟩, row_034, ⟨⟨True.intro, row_035, True.intro⟩, row_036, True.intro⟩⟩⟩, row_037, ⟨⟨⟨⟨True.intro, row_038, True.intro⟩, row_039, True.intro⟩, row_040, ⟨⟨True.intro, row_041, True.intro⟩, row_042, True.intro⟩⟩, row_043, ⟨⟨⟨True.intro, row_044, True.intro⟩, row_045, True.intro⟩, row_046, ⟨⟨True.intro, row_047, True.intro⟩, row_048, True.intro⟩⟩⟩⟩⟩, row_049, ⟨⟨⟨⟨⟨⟨True.intro, row_050, True.intro⟩, row_051, ⟨True.intro, row_052, True.intro⟩⟩, row_053, ⟨⟨True.intro, row_054, True.intro⟩, row_055, True.intro⟩⟩, row_056, ⟨⟨⟨True.intro, row_057, True.intro⟩, row_058, True.intro⟩, row_059, ⟨⟨True.intro, row_060, True.intro⟩, row_061, True.intro⟩⟩⟩, row_062, ⟨⟨⟨⟨True.intro, row_063, True.intro⟩, row_064, True.intro⟩, row_065, ⟨⟨True.intro, row_066, True.intro⟩, row_067, True.intro⟩⟩, row_068, ⟨⟨⟨True.intro, row_069, True.intro⟩, row_070, True.intro⟩, row_071, ⟨⟨True.intro, row_072, True.intro⟩, row_073, True.intro⟩⟩⟩⟩, row_074, ⟨⟨⟨⟨⟨True.intro, row_075, True.intro⟩, row_076, True.intro⟩, row_077, ⟨⟨True.intro, row_078, True.intro⟩, row_079, True.intro⟩⟩, row_080, ⟨⟨⟨True.intro, row_081, True.intro⟩, row_082, True.intro⟩, row_083, ⟨⟨True.intro, row_084, True.intro⟩, row_085, True.intro⟩⟩⟩, row_086, ⟨⟨⟨⟨True.intro, row_087, True.intro⟩, row_088, True.intro⟩, row_089, ⟨⟨True.intro, row_090, True.intro⟩, row_091, True.intro⟩⟩, row_092, ⟨⟨⟨True.intro, row_093, True.intro⟩, row_094, True.intro⟩, row_095, ⟨⟨True.intro, row_096, True.intro⟩, row_097, True.intro⟩⟩⟩⟩⟩⟩, row_098, ⟨⟨⟨⟨⟨⟨⟨True.intro, row_099, True.intro⟩, row_100, ⟨True.intro, row_101, True.intro⟩⟩, row_102, ⟨⟨True.intro, row_103, True.intro⟩, row_104, True.intro⟩⟩, row_105, ⟨⟨⟨True.intro, row_106, True.intro⟩, row_107, True.intro⟩, row_108, ⟨⟨True.intro, row_109, True.intro⟩, row_110, True.intro⟩⟩⟩, row_111, ⟨⟨⟨⟨True.intro, row_112, True.intro⟩, row_113, True.intro⟩, row_114, ⟨⟨True.intro, row_115, True.intro⟩, row_116, True.intro⟩⟩, row_117, ⟨⟨⟨True.intro, row_118, True.intro⟩, row_119, True.intro⟩, row_120, ⟨⟨True.intro, row_121, True.intro⟩, row_122, True.intro⟩⟩⟩⟩, row_123, ⟨⟨⟨⟨⟨True.intro, row_124, True.intro⟩, row_125, True.intro⟩, row_126, ⟨⟨True.intro, row_127, True.intro⟩, row_128, True.intro⟩⟩, row_129, ⟨⟨⟨True.intro, row_130, True.intro⟩, row_131, True.intro⟩, row_132, ⟨⟨True.intro, row_133, True.intro⟩, row_134, True.intro⟩⟩⟩, row_135, ⟨⟨⟨⟨True.intro, row_136, True.intro⟩, row_137, True.intro⟩, row_138, ⟨⟨True.intro, row_139, True.intro⟩, row_140, True.intro⟩⟩, row_141, ⟨⟨⟨True.intro, row_142, True.intro⟩, row_143, True.intro⟩, row_144, ⟨⟨True.intro, row_145, True.intro⟩, row_146, True.intro⟩⟩⟩⟩⟩, row_147, ⟨⟨⟨⟨⟨⟨True.intro, row_148, True.intro⟩, row_149, ⟨True.intro, row_150, True.intro⟩⟩, row_151, ⟨⟨True.intro, row_152, True.intro⟩, row_153, True.intro⟩⟩, row_154, ⟨⟨⟨True.intro, row_155, True.intro⟩, row_156, True.intro⟩, row_157, ⟨⟨True.intro, row_158, True.intro⟩, row_159, True.intro⟩⟩⟩, row_160, ⟨⟨⟨⟨True.intro, row_161, True.intro⟩, row_162, True.intro⟩, row_163, ⟨⟨True.intro, row_164, True.intro⟩, row_165, True.intro⟩⟩, row_166, ⟨⟨⟨True.intro, row_167, True.intro⟩, row_168, True.intro⟩, row_169, ⟨⟨True.intro, row_170, True.intro⟩, row_171, True.intro⟩⟩⟩⟩, row_172, ⟨⟨⟨⟨⟨True.intro, row_173, True.intro⟩, row_174, True.intro⟩, row_175, ⟨⟨True.intro, row_176, True.intro⟩, row_177, True.intro⟩⟩, row_178, ⟨⟨⟨True.intro, row_179, True.intro⟩, row_180, True.intro⟩, row_181, ⟨⟨True.intro, row_182, True.intro⟩, row_183, True.intro⟩⟩⟩, row_184, ⟨⟨⟨⟨True.intro, row_185, True.intro⟩, row_186, True.intro⟩, row_187, ⟨⟨True.intro, row_188, True.intro⟩, row_189, True.intro⟩⟩, row_190, ⟨⟨⟨True.intro, row_191, True.intro⟩, row_192, True.intro⟩, row_193, ⟨⟨True.intro, row_194, True.intro⟩, row_195, True.intro⟩⟩⟩⟩⟩⟩⟩
  exact checkedRows_of_complete_enumeration hFast
    (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)


-- Diagnostic declaration boundary; no proof change.
#check checked_rows

theorem checked_widths : rankTree.All (fun w _r =>
    w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true) := by decide

-- Diagnostic declaration boundary; no proof change.
#check checked_widths

theorem checked_initials : cutRoots.all (checkInitial rankTree 4) = true := by decide

-- Diagnostic declaration boundary; no proof change.
#check checked_initials

theorem cut_root_count : cutRoots.length = 142 := by decide

-- Diagnostic declaration boundary; no proof change.
#check cut_root_count

theorem numeric_after_five_no_new_dependent_prefix
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r, hr, hr4⟩ := checkInitial_sound hc
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    rankTree checked_rows checked_widths n hn t d L r hd hL hr
  omega

-- Diagnostic declaration boundary; no proof change.
#check numeric_after_five_no_new_dependent_prefix

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms cut_root_count
#print axioms numeric_after_five_no_new_dependent_prefix
end P196.Direct196Nongrowth.D17NewDependentRankCuts
