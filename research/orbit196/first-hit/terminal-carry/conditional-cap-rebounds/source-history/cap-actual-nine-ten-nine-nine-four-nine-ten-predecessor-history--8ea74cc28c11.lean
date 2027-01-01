import Lean
import P196.Actual196TwoTwoOneZeroTenOneHighSeventhObstruction
import P196.Agent104P620Witness.PrefixCertificate

/-! A restriction of the SAME actual predecessor of [9,10,9,9,4,9,10].
Certificate data comes only from already saved ab082389 rows. Lean checks
the complete executable inverse. Fifty immediate predecessors are excluded;
all nineteen unresolved rows remain. Existing generic rank results 和 the exact prior seven-column actual
projection receive no new novelty credit. The latter is imported directly. -/
namespace CapActualNineTenNineNineFourNineTenPredecessorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn SevenColumn.Certificate
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capSelectedSevenPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoTwoOneZeroTenOneHighSeventhObstruction
    (`Actual196TwoTwoOneZeroTenOneHighSeventhObstruction ++ n.getId)))

private def ranks : RankTree :=
  (.node 1113284417 [4,12,11,12,0,6,13] 0 (.node 1003540233 [2,6,5,9,18,16,0] 1 (.node 976163130 [1,14,4,8,10,18,16] 0 (.node 948726297 [1,3,2,17,8,13,0] 0 (.node 947456055 [1,2,12,3,5,0,3] 0 (.node 947389582 [1,2,11,12,10,16,11] 0 (.node 947389571 [1,2,11,12,10,16,0] 0 (.node 947385723 [1,2,11,12,0,3,9] 0 (.node 947385722 [1,2,11,12,0,3,8] 0 .empty .empty) .empty) (.node 947389572 [1,2,11,12,10,16,1] 0 .empty .empty)) (.node 947389778 [1,2,11,12,11,7,17] 0 (.node 947389767 [1,2,11,12,11,7,6] 0 (.node 947389583 [1,2,11,12,10,16,12] 0 .empty .empty) .empty) (.node 947456054 [1,2,12,3,5,0,2] 0 .empty .empty))) (.node 947460110 [1,2,12,3,16,4,11] 0 (.node 947456268 [1,2,12,3,5,11,7] 0 (.node 947456066 [1,2,12,3,5,0,14] 0 (.node 947456061 [1,2,12,3,5,0,9] 0 .empty .empty) .empty) (.node 947456279 [1,2,12,3,5,11,18] 0 .empty .empty)) (.node 948709415 [1,3,2,14,18,17,9] 0 (.node 948709405 [1,3,2,14,18,16,18] 0 .empty .empty) (.node 948726286 [1,3,2,17,8,12,8] 0 .empty .empty)))) (.node 950433980 [1,3,16,0,8,2,1] 0 (.node 948800537 [1,3,3,9,5,6,7] 0 (.node 948800342 [1,3,3,9,4,15,2] 0 (.node 948796824 [1,3,3,8,14,0,18] 0 (.node 948796630 [1,3,3,8,13,9,14] 0 .empty .empty) .empty) (.node 948800353 [1,3,3,9,4,15,13] 0 .empty .empty)) (.node 950276843 [1,3,14,15,9,15,13] 0 (.node 948800548 [1,3,3,9,5,6,18] 0 (.node 948800538 [1,3,3,9,5,6,8] 0 .empty .empty) .empty) (.node 950433957 [1,3,16,0,8,0,16] 0 .empty .empty))) (.node 976163112 [1,14,4,8,10,17,17] 0 (.node 976163107 [1,14,4,8,10,17,12] 0 (.node 950597587 [1,3,17,5,5,5,18] 0 (.node 950434027 [1,3,16,0,8,4,10] 0 .empty .empty) .empty) (.node 976163108 [1,14,4,8,10,17,13] 0 .empty .empty)) (.node 976163128 [1,14,4,8,10,18,14] 0 (.node 976163113 [1,14,4,8,10,17,18] 0 .empty .empty) (.node 976163129 [1,14,4,8,10,18,15] 0 .empty .empty))))) (.node 1000777084 [2,5,3,6,2,13,2] 1 (.node 976811112 [1,14,9,8,0,18,3] 0 (.node 976490370 [1,14,6,18,5,9,0] 0 (.node 976490354 [1,14,6,18,5,8,3] 0 (.node 976490350 [1,14,6,18,5,7,18] 0 (.node 976490349 [1,14,6,18,5,7,17] 0 .empty .empty) .empty) (.node 976490355 [1,14,6,18,5,8,4] 0 .empty .empty)) (.node 976490376 [1,14,6,18,5,9,6] 0 (.node 976490375 [1,14,6,18,5,9,5] 0 (.node 976490371 [1,14,6,18,5,9,1] 0 .empty .empty) .empty) (.node 976811111 [1,14,9,8,0,18,2] 0 .empty .empty))) (.node 1000769337 [2,5,3,5,0,4,7] 0 (.node 1000769316 [2,5,3,5,0,3,5] 0 (.node 976811117 [1,14,9,8,0,18,8] 0 (.node 976811116 [1,14,9,8,0,18,7] 0 .empty .empty) .empty) (.node 1000769317 [2,5,3,5,0,3,6] 0 .empty .empty)) (.node 1000769746 [2,5,3,5,1,6,17] 1 (.node 1000769339 [2,5,3,5,0,4,9] 0 .empty .empty) (.node 1000769747 [2,5,3,5,1,6,18] 1 .empty .empty)))) (.node 1000916930 [2,5,4,7,10,1,8] 1 (.node 1000777494 [2,5,3,6,3,15,13] 1 (.node 1000777107 [2,5,3,6,2,14,6] 1 (.node 1000777105 [2,5,3,6,2,14,4] 1 (.node 1000777085 [2,5,3,6,2,13,3] 1 .empty .empty) .empty) (.node 1000777493 [2,5,3,6,3,15,12] 1 .empty .empty)) (.node 1000916908 [2,5,4,7,10,0,5] 1 (.node 1000777515 [2,5,3,6,3,16,15] 1 (.node 1000777514 [2,5,3,6,3,16,14] 1 .empty .empty) .empty) (.node 1000916909 [2,5,4,7,10,0,6] 1 .empty .empty))) (.node 1000924676 [2,5,4,8,12,10,2] 1 (.node 1000917318 [2,5,4,7,11,2,16] 1 (.node 1000917317 [2,5,4,7,11,2,15] 1 (.node 1000916931 [2,5,4,7,10,1,9] 1 .empty .empty) .empty) (.node 1000917338 [2,5,4,7,11,3,17] 1 .empty .empty)) (.node 1003540212 [2,6,5,9,18,14,17] 1 (.node 1000924677 [2,5,4,8,12,10,3] 1 .empty .empty) (.node 1003540213 [2,6,5,9,18,14,18] 1 .empty .empty)))))) (.node 1056756693 [3,8,14,16,11,16,6] 1 (.node 1006551626 [2,7,9,12,0,12,7] 1 (.node 1003721567 [2,6,6,17,8,2,17] 1 (.node 1003581743 [2,6,5,16,0,15,14] 0 (.node 1003574338 [2,6,5,14,18,6,0] 0 (.node 1003574318 [2,6,5,14,18,4,18] 1 (.node 1003574317 [2,6,5,14,18,4,17] 1 .empty .empty) .empty) (.node 1003574339 [2,6,5,14,18,6,1] 1 .empty .empty)) (.node 1003581766 [2,6,5,16,0,16,18] 0 (.node 1003581765 [2,6,5,16,0,16,17] 0 (.node 1003581744 [2,6,5,16,0,15,15] 0 .empty .empty) .empty) (.node 1003721160 [2,6,6,17,7,0,9] 1 .empty .empty))) (.node 1003729335 [2,6,6,18,10,12,14] 1 (.node 1003728948 [2,6,6,18,9,11,7] 1 (.node 1003728928 [2,6,6,18,9,10,6] 1 (.node 1003728927 [2,6,6,18,9,10,5] 1 .empty .empty) .empty) (.node 1003728949 [2,6,6,18,9,11,8] 1 .empty .empty)) (.node 1003729357 [2,6,6,18,10,13,17] 1 (.node 1003729337 [2,6,6,18,10,12,16] 1 .empty .empty) (.node 1003729358 [2,6,6,18,10,13,18] 0 .empty .empty)))) (.node 1056108349 [3,8,9,17,1,16,18] 1 (.node 1056108336 [3,8,9,17,1,16,5] 1 (.node 1006872853 [2,7,12,1,16,9,1] 1 (.node 1006872759 [2,7,12,1,16,4,2] 1 (.node 1006872712 [2,7,12,1,16,1,12] 1 .empty .empty) .empty) (.node 1007199973 [2,7,14,11,10,11,17] 1 .empty .empty)) (.node 1056108339 [3,8,9,17,1,16,8] 1 (.node 1056108338 [3,8,9,17,1,16,7] 1 (.node 1056108337 [3,8,9,17,1,16,6] 1 .empty .empty) .empty) (.node 1056108347 [3,8,9,17,1,16,16] 1 .empty .empty))) (.node 1056756683 [3,8,14,16,11,15,15] 1 (.node 1056108381 [3,8,9,17,1,18,12] 1 (.node 1056108380 [3,8,9,17,1,18,11] 1 (.node 1056108379 [3,8,9,17,1,18,10] 1 .empty .empty) .empty) (.node 1056108382 [3,8,9,17,1,18,13] 1 .empty .empty)) (.node 1056756685 [3,8,14,16,11,15,17] 1 (.node 1056756684 [3,8,14,16,11,15,16] 1 .empty .empty) (.node 1056756686 [3,8,14,16,11,15,18] 0 .empty .empty))))) (.node 1107683230 [4,10,6,12,7,11,7] 2 (.node 1107666936 [4,10,6,10,0,8,15] 4 (.node 1056756728 [3,8,14,16,11,18,3] 1 (.node 1056756726 [3,8,14,16,11,18,1] 1 (.node 1056756725 [3,8,14,16,11,18,0] 1 (.node 1056756695 [3,8,14,16,11,16,8] 1 .empty .empty) .empty) (.node 1056756727 [3,8,14,16,11,18,2] 1 .empty .empty)) (.node 1107666893 [4,10,6,10,0,6,10] 4 (.node 1056756738 [3,8,14,16,11,18,13] 1 (.node 1056756736 [3,8,14,16,11,18,11] 1 .empty .empty) .empty) (.node 1107666896 [4,10,6,10,0,6,13] 4 .empty .empty))) (.node 1107682414 [4,10,6,12,5,6,8] 2 (.node 1107667755 [4,10,6,10,2,13,17] 2 (.node 1107667753 [4,10,6,10,2,13,15] 2 (.node 1107666939 [4,10,6,10,0,8,18] 1 .empty .empty) .empty) (.node 1107682411 [4,10,6,12,5,6,5] 2 .empty .empty)) (.node 1107682457 [4,10,6,12,5,8,13] 2 (.node 1107682454 [4,10,6,12,5,8,10] 2 .empty .empty) (.node 1107683228 [4,10,6,12,7,11,5] 2 .empty .empty)))) (.node 1107962595 [4,10,8,15,2,8,15] 2 (.node 1107961779 [4,10,8,15,0,3,16] 2 (.node 1107961736 [4,10,8,15,0,1,11] 2 (.node 1107683273 [4,10,6,12,7,13,12] 2 (.node 1107683271 [4,10,6,12,7,13,10] 2 .empty .empty) .empty) (.node 1107961738 [4,10,8,15,0,1,13] 2 .empty .empty)) (.node 1107962552 [4,10,8,15,2,6,10] 2 (.node 1107961781 [4,10,8,15,0,3,18] 2 .empty .empty) (.node 1107962555 [4,10,8,15,2,6,13] 2 .empty .empty))) (.node 1113270057 [4,12,11,9,17,10,17] 2 (.node 1107977256 [4,10,8,17,5,1,8] 2 (.node 1107977254 [4,10,8,17,5,1,6] 2 (.node 1107962598 [4,10,8,15,2,8,18] 0 .empty .empty) .empty) (.node 1113270055 [4,12,11,9,17,10,15] 2 .empty .empty)) (.node 1113270099 [4,12,11,9,17,13,2] 2 (.node 1113270097 [4,12,11,9,17,13,0] 1 .empty .empty) (.node 1113284414 [4,12,11,12,0,6,10] 0 .empty .empty))))))) (.node 1330812669 [9,5,8,15,5,13,1] 3 (.node 1319111477 [9,0,14,0,6,7,16] 3 (.node 1119749975 [4,15,4,4,12,9,4] 2 (.node 1113579257 [4,12,13,17,0,1,11] 2 (.node 1113285274 [4,12,11,12,2,13,15] 1 (.node 1113285231 [4,12,11,12,2,11,10] 1 (.node 1113284460 [4,12,11,12,0,8,18] 0 (.node 1113284457 [4,12,11,12,0,8,15] 0 .empty .empty) .empty) (.node 1113285233 [4,12,11,12,2,11,12] 1 .empty .empty)) (.node 1113564897 [4,12,13,14,17,5,15] 2 (.node 1113564083 [4,12,13,14,15,0,18] 2 (.node 1113285276 [4,12,11,12,2,13,17] 1 .empty .empty) .empty) (.node 1113564900 [4,12,13,14,17,5,18] 0 .empty .empty))) (.node 1113580076 [4,12,13,17,2,6,13] 2 (.node 1113579302 [4,12,13,17,0,3,18] 2 (.node 1113579300 [4,12,13,17,0,3,16] 2 (.node 1113579259 [4,12,13,17,0,1,13] 2 .empty .empty) .empty) (.node 1113580073 [4,12,13,17,2,6,10] 2 .empty .empty)) (.node 1113580119 [4,12,13,17,2,8,18] 1 (.node 1113580116 [4,12,13,17,2,8,15] 2 .empty .empty) (.node 1119749881 [4,15,4,4,12,4,5] 2 .empty .empty)))) (.node 1219511396 [6,17,9,14,4,17,6] 2 (.node 1219511313 [6,17,9,14,4,12,18] 2 (.node 1219511308 [6,17,9,14,4,12,13] 2 (.node 1219511307 [6,17,9,14,4,12,12] 2 (.node 1120397886 [4,15,9,4,2,4,15] 2 .empty .empty) .empty) (.node 1219511311 [6,17,9,14,4,12,16] 2 .empty .empty)) (.node 1219511392 [6,17,9,14,4,17,2] 2 (.node 1219511332 [6,17,9,14,4,13,18] 2 (.node 1219511327 [6,17,9,14,4,13,13] 2 .empty .empty) .empty) (.node 1219511393 [6,17,9,14,4,17,3] 2 .empty .empty))) (.node 1319109776 [9,0,14,0,1,13,6] 5 (.node 1219511417 [6,17,9,14,4,18,8] 2 (.node 1219511412 [6,17,9,14,4,18,3] 2 (.node 1219511398 [6,17,9,14,4,17,8] 2 .empty .empty) .empty) (.node 1319109771 [9,0,14,0,1,13,1] 5 .empty .empty)) (.node 1319109862 [9,0,14,0,1,17,16] 2 (.node 1319109857 [9,0,14,0,1,17,11] 5 .empty .empty) (.node 1319111473 [9,0,14,0,6,7,12] 3 .empty .empty))))) (.node 1330192273 [9,5,4,0,16,2,12] 3 (.node 1319699460 [9,0,18,10,1,3,6] 3 (.node 1319142424 [9,0,14,4,16,2,12] 3 (.node 1319140893 [9,0,14,4,11,17,1] 3 (.node 1319140813 [9,0,14,4,11,12,16] 3 (.node 1319140808 [9,0,14,4,11,12,11] 3 .empty .empty) .empty) (.node 1319140898 [9,0,14,4,11,17,6] 3 .empty .empty)) (.node 1319142513 [9,0,14,4,16,7,6] 3 (.node 1319142509 [9,0,14,4,16,7,2] 3 (.node 1319142428 [9,0,14,4,16,2,16] 3 .empty .empty) .empty) (.node 1319699456 [9,0,18,10,1,3,2] 3 .empty .empty))) (.node 1319701175 [9,0,18,10,5,17,11] 3 (.node 1319701089 [9,0,18,10,5,13,1] 3 (.node 1319699546 [9,0,18,10,1,7,16] 3 (.node 1319699542 [9,0,18,10,1,7,12] 3 .empty .empty) .empty) (.node 1319701094 [9,0,18,10,5,13,6] 3 .empty .empty)) (.node 1319730493 [9,0,18,14,11,2,12] 3 (.node 1319701180 [9,0,18,10,5,17,16] 1 .empty .empty) (.node 1319730497 [9,0,18,14,11,2,16] 3 .empty .empty)))) (.node 1330223053 [9,5,4,5,6,7,12] 2 (.node 1330221356 [9,5,4,5,1,13,6] 1 (.node 1330192362 [9,5,4,0,16,7,6] 3 (.node 1330192358 [9,5,4,0,16,7,2] 2 (.node 1330192277 [9,5,4,0,16,2,16] 3 .empty .empty) .empty) (.node 1330221351 [9,5,4,5,1,13,1] 1 .empty .empty)) (.node 1330222967 [9,5,4,5,6,3,2] 2 (.node 1330221442 [9,5,4,5,1,17,16] 1 (.node 1330221437 [9,5,4,5,1,17,11] 1 .empty .empty) .empty) (.node 1330222971 [9,5,4,5,6,3,6] 2 .empty .empty))) (.node 1330811036 [9,5,8,15,1,3,2] 3 (.node 1330781975 [9,5,8,10,15,12,11] 3 (.node 1330780346 [9,5,8,10,11,2,16] 3 (.node 1330223057 [9,5,4,5,6,7,16] 2 .empty .empty) .empty) (.node 1330781980 [9,5,8,10,15,12,16] 1 .empty .empty)) (.node 1330811122 [9,5,8,15,1,7,12] 3 (.node 1330811040 [9,5,8,15,1,3,6] 3 .empty .empty) (.node 1330811126 [9,5,8,15,1,7,16] 3 .empty .empty)))))) (.node 1744289304 [18,1,8,10,12,6,4] 4 (.node 1542675130 [13,15,0,9,10,5,17] 3 (.node 1520390398 [13,6,0,9,10,14,5] 0 (.node 1520390230 [13,6,0,9,10,5,8] 0 (.node 1330812760 [9,5,8,15,5,17,16] 2 (.node 1330812755 [9,5,8,15,5,17,11] 3 (.node 1330812674 [9,5,8,15,5,13,6] 3 .empty .empty) .empty) (.node 1520390227 [13,6,0,9,10,5,5] 0 .empty .empty)) (.node 1520390268 [13,6,0,9,10,7,8] 0 (.node 1520390239 [13,6,0,9,10,5,17] 0 (.node 1520390236 [13,6,0,9,10,5,14] 0 .empty .empty) .empty) (.node 1520390277 [13,6,0,9,10,7,17] 0 .empty .empty))) (.node 1520390448 [13,6,0,9,10,16,17] 0 (.node 1520390410 [13,6,0,9,10,14,17] 0 (.node 1520390407 [13,6,0,9,10,14,14] 0 (.node 1520390401 [13,6,0,9,10,14,8] 0 .empty .empty) .empty) (.node 1520390439 [13,6,0,9,10,16,8] 0 .empty .empty)) (.node 1542675121 [13,15,0,9,10,5,8] 3 (.node 1542675118 [13,15,0,9,10,5,5] 3 .empty .empty) (.node 1542675127 [13,15,0,9,10,5,14] 3 .empty .empty)))) (.node 1744224333 [18,1,8,1,3,6,13] 6 (.node 1542675298 [13,15,0,9,10,14,14] 3 (.node 1542675289 [13,15,0,9,10,14,5] 3 (.node 1542675168 [13,15,0,9,10,7,17] 3 (.node 1542675159 [13,15,0,9,10,7,8] 3 .empty .empty) .empty) (.node 1542675292 [13,15,0,9,10,14,8] 3 .empty .empty)) (.node 1542675339 [13,15,0,9,10,16,17] 3 (.node 1542675330 [13,15,0,9,10,16,8] 3 (.node 1542675301 [13,15,0,9,10,14,17] 3 .empty .empty) .empty) (.node 1744224324 [18,1,8,1,3,6,4] 6 .empty .empty))) (.node 1744286055 [18,1,8,10,3,6,4] 4 (.node 1744227744 [18,1,8,1,12,15,4] 4 (.node 1744224504 [18,1,8,1,3,15,13] 3 (.node 1744224495 [18,1,8,1,3,15,4] 6 .empty .empty) .empty) (.node 1744227753 [18,1,8,1,12,15,13] 4 .empty .empty)) (.node 1744286226 [18,1,8,10,3,15,4] 4 (.node 1744286064 [18,1,8,10,3,6,13] 4 .empty .empty) (.node 1744286235 [18,1,8,10,3,15,13] 4 .empty .empty))))) (.node 1766570955 [18,10,8,10,3,6,13] 2 (.node 1745400633 [18,1,17,1,12,15,4] 4 (.node 1745397222 [18,1,17,1,3,6,13] 4 (.node 1744289484 [18,1,8,10,12,15,13] 4 (.node 1744289475 [18,1,8,10,12,15,4] 4 (.node 1744289313 [18,1,8,10,12,6,13] 4 .empty .empty) .empty) (.node 1745397213 [18,1,17,1,3,6,4] 4 .empty .empty)) (.node 1745400462 [18,1,17,1,12,6,4] 4 (.node 1745397393 [18,1,17,1,3,15,13] 4 (.node 1745397384 [18,1,17,1,3,15,4] 4 .empty .empty) .empty) (.node 1745400471 [18,1,17,1,12,6,13] 4 .empty .empty))) (.node 1766512473 [18,10,8,1,12,6,13] 4 (.node 1745458953 [18,1,17,10,3,6,13] 4 (.node 1745458944 [18,1,17,10,3,6,4] 4 (.node 1745400642 [18,1,17,1,12,15,13] 2 .empty .empty) .empty) (.node 1766512464 [18,10,8,1,12,6,4] 4 .empty .empty)) (.node 1766512644 [18,10,8,1,12,15,13] 4 (.node 1766512635 [18,10,8,1,12,15,4] 3 .empty .empty) (.node 1766570946 [18,10,8,10,3,6,4] 2 .empty .empty)))) (.node 1767685362 [18,10,17,1,12,6,13] 2 (.node 1766574366 [18,10,8,10,12,15,4] 3 (.node 1766574195 [18,10,8,10,12,6,4] 3 (.node 1766571126 [18,10,8,10,3,15,13] 2 (.node 1766571117 [18,10,8,10,3,15,4] 2 .empty .empty) .empty) (.node 1766574204 [18,10,8,10,12,6,13] 3 .empty .empty)) (.node 1767682113 [18,10,17,1,3,6,13] 4 (.node 1766574375 [18,10,8,10,12,15,13] 3 .empty .empty) (.node 1767685353 [18,10,17,1,12,6,4] 4 .empty .empty))) (.node 1767747084 [18,10,17,10,12,6,4] 4 (.node 1767744006 [18,10,17,10,3,15,4] 4 (.node 1767743844 [18,10,17,10,3,6,13] 4 (.node 1767743835 [18,10,17,10,3,6,4] 4 .empty .empty) .empty) (.node 1767744015 [18,10,17,10,3,15,13] 4 .empty .empty)) (.node 1767747255 [18,10,17,10,12,15,4] 4 (.node 1767747093 [18,10,17,10,12,6,13] 4 .empty .empty) (.node 1767747264 [18,10,17,10,12,15,13] 3 .empty .empty))))))))

private theorem checked_fast : CheckedRows ranks fastPrefixPredecessors := by
  unfold CheckedRows
  decide +kernel

private theorem breaks_reflection :
    ranks.All (fun p _ =>
      p.getD 0 0≠p.getD 6 0 ∨ p.getD 1 0≠p.getD 5 0 ∨ p.getD 2 0≠p.getD 4 0) := by
  decide +kernel

def RemainingSevenWords : List (List Nat) :=
  [[4,15,9,9,1,9,15],
   [4,15,9,9,1,14,14],
   [18,1,8,1,12,6,4],
   [18,1,8,1,12,6,13],
   [18,1,17,10,3,15,4],
   [18,1,17,10,3,15,13],
   [18,1,17,10,12,6,4],
   [18,1,17,10,12,6,13],
   [18,1,17,10,12,15,4],
   [18,1,17,10,12,15,13],
   [18,10,8,1,3,6,4],
   [18,10,8,1,3,6,13],
   [18,10,8,1,3,15,4],
   [18,10,8,1,3,15,13],
   [18,10,17,1,3,6,4],
   [18,10,17,1,3,15,4],
   [18,10,17,1,3,15,13],
   [18,10,17,1,12,15,4],
   [18,10,17,1,12,15,13]]

private theorem actual_seven_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=p)
    (hbad : p.getD 0 0≠p.getD 6 0 ∨
      p.getD 1 0≠p.getD 5 0 ∨ p.getD 2 0≠p.getD 4 0) : 8≤L := by
  by_cases hwide : 8≤L
  · exact hwide
  · have hL7 : L=7 := by omega
    have ha := canonical_admissible _ _ _ hd
    rcases hbad with hbad | hbad | hbad
    · exact (capSelectedSevenPrior% actual_seven_nonreflection_width)
        t L d p hL hd hp hbad
    · have href := ha.2.2.2.1 1 (by omega)
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
      have h5 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
      change columnSum d L 1=p.getD 1 0 at h1
      change columnSum d L 5=p.getD 5 0 at h5
      have hi : L-1-1=5 := by omega
      rw [hi,h1,h5] at href
      exact False.elim (hbad href)
    · have href := ha.2.2.2.1 2 (by omega)
      have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
      have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
      change columnSum d L 2=p.getD 2 0 at h2
      change columnSum d L 4=p.getD 4 0 at h4
      have hi : L-1-2=4 := by omega
      rw [hi,h2,h4] at href
      exact False.elim (hbad href)

private theorem ranked_actual_impossible :
    ∀ (r : Nat) (p : List Nat), lookup ranks p=some r →
      ∀ (t L : Nat) (d : Nat → Nat), 7≤L →
        Canonical (orbit 196 t) d L →
        wordPrefix (columnSum d L) 7=p → False := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro p hr t L d hL hd hp
    have hbad : p.getD 0 0≠p.getD 6 0 ∨
        p.getD 1 0≠p.getD 5 0 ∨ p.getD 2 0≠p.getD 4 0 :=
      lookup_all breaks_reflection hr
    have hL8 := actual_seven_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,hmem⟩ := (capSelectedSevenPrior% same_actual_seven_predecessor)
      t L d p hL8 hd hp
    obtain ⟨s,hs,hlt⟩ := checkedRows_closed checked_fast hr hmem
    exact ih s hlt (wordPrefix (columnSum e K) 7) hs (t-1) K e hK he rfl

private theorem checked_partition :
    (fastPrefixPredecessors [9,10,9,9,4,9,10]).all
      (fun p => (lookup ranks p).isSome || decide (p∈RemainingSevenWords))=true := by
  decide +kernel

def NineTenNineNineFourNineTenPredecessorHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7≤L ∧
  wordPrefix (columnSum d L) 7=[9,10,9,9,4,9,10] ∧ 8≤L ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ 7≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L)) ∧
    wordPrefix (columnSum e K) 7∈RemainingSevenWords ∧
    LongCompatible [9,10,9,9,4,9,10] (wordPrefix (columnSum e K) 7) ∧
    forwardPrefix (wordPrefix (columnSum e K) 7)
      (DecimalDigits.carry (columnSum e K) (K-7))=[9,10,9,9,4,9,10]

theorem actual_nine_ten_nine_nine_four_nine_ten_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[9,10,9,9,4,9,10]) :
    NineTenNineNineFourNineTenPredecessorHistory t L d := by
  have hL8 := actual_seven_nonreflection_width t L d [9,10,9,9,4,9,10]
    hL hd hp (Or.inl (by decide))
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 7≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 7=[9,10,9,9,4,9,10] := by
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
  have hpart := List.all_eq_true.mp checked_partition (wordPrefix q 7) hfast
  have hkeep : wordPrefix q 7∈RemainingSevenWords := by
    cases hr : lookup ranks (wordPrefix q 7) with
    | none => simpa [hr] using hpart
    | some r =>
        exact False.elim (ranked_actual_impossible r (wordPrefix q 7) hr
          (t-1) K e hK he rfl)
  have hmode : (DecimalDigits.carry q K=0 ∧ K=L) ∨
      (DecimalDigits.carry q K=1 ∧ K+1=L) := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    by_cases ho : DecimalDigits.carry q K=0
    · exact Or.inl ⟨ho,by simpa only [nextWidth,ho,if_true] using hw⟩
    · have ho1 : DecimalDigits.carry q K=1 := by omega
      exact Or.inr ⟨ho1,by simpa only [nextWidth,ho,if_false] using hw⟩
  have hcompat := actual_longCompatible q K 7 ha (by decide) hK
  rw [hcols] at hcompat
  have hforward := actual_forwardPrefix q K 7 ha hK
  rw [hcols] at hforward
  exact ⟨hd,hL,hp,hL8,e,K,he,by omega,hK,hw,hmap,hmode,hkeep,hcompat,hforward⟩

end CapActualNineTenNineNineFourNineTenPredecessorHistory

#print axioms CapActualNineTenNineNineFourNineTenPredecessorHistory.actual_nine_ten_nine_nine_four_nine_ten_predecessor
