import P196.Direct196Nongrowth.OlderFiveForcedHistory

/-! Correlated six-column lifts of the accepted older four-nongrowth chain.
The 256 new rank rows and 17 lifted inverse rows are checked against the complete
executable prefix inverse. All input records were previously saved; no physical
realization of a surviving branch or complete exclusion of P196 is asserted. -/
namespace P196.Direct196Nongrowth.OldestSixLiftedFork
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
  (RankTree.node 59617760 [5,1,8,17,2,16] 1
  (RankTree.node 53381494 [2,10,11,13,3,6] 4
  (RankTree.node 50368477 [1,6,9,7,16,9] 0
  (RankTree.node 50213439 [1,5,5,15,7,11] 0
  (RankTree.node 50054648 [1,4,1,12,10,3] 0
  (RankTree.node 50046902 [1,4,0,10,1,9] 0
  (RankTree.node 50046881 [1,4,0,10,0,7] 0
  (RankTree.node 50046880 [1,4,0,10,0,6] 0
  (RankTree.node 50046879 [1,4,0,10,0,5] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 50046901 [1,4,0,10,1,8] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 50054625 [1,4,1,12,8,18] 0
  (RankTree.node 50054624 [1,4,1,12,8,17] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50054647 [1,4,1,12,10,2] 0
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 50054670 [1,4,1,12,11,6] 0
  (RankTree.node 50054654 [1,4,1,12,10,9] 0
  (RankTree.node 50054649 [1,4,1,12,10,4] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50054669 [1,4,1,12,11,5] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 50055079 [1,4,1,13,13,16] 0
  (RankTree.node 50055078 [1,4,1,13,13,15] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50213438 [1,5,5,15,7,10] 0
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 50221227 [1,5,6,17,18,9] 0
  (RankTree.node 50213847 [1,5,5,16,10,1] 0
  (RankTree.node 50213460 [1,5,5,15,8,13] 0
  (RankTree.node 50213459 [1,5,5,15,8,12] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50213846 [1,5,5,16,10,0] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 50221206 [1,5,6,17,17,7] 0
  (RankTree.node 50213867 [1,5,5,16,11,2] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50221207 [1,5,6,17,17,8] 0
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 50361117 [1,6,8,6,9,2] 0
  (RankTree.node 50361096 [1,6,8,6,8,0] 0
  (RankTree.node 50221228 [1,5,6,17,18,10] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50361097 [1,6,8,6,8,1] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 50368456 [1,6,9,7,15,7] 0
  (RankTree.node 50361118 [1,6,8,6,9,3] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50368457 [1,6,9,7,15,8] 0
  RankTree.empty
  RankTree.empty)))))
  (RankTree.node 53063054 [2,8,3,5,1,6] 1
  (RankTree.node 53047536 [2,8,1,0,1,11] 1
  (RankTree.node 50633402 [1,8,10,0,13,17] 0
  (RankTree.node 50368865 [1,6,9,8,17,17] 0
  (RankTree.node 50368478 [1,6,9,7,16,10] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50368866 [1,6,9,8,17,18] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 50633406 [1,8,10,0,14,2] 0
  (RankTree.node 50633403 [1,8,10,0,13,18] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50633407 [1,8,10,0,14,3] 0
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 53047581 [2,8,1,0,3,18] 1
  (RankTree.node 53047539 [2,8,1,0,1,14] 1
  (RankTree.node 53047538 [2,8,1,0,1,13] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53047579 [2,8,1,0,3,16] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53063026 [2,8,3,4,18,16] 1
  (RankTree.node 53063025 [2,8,3,4,18,15] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53063028 [2,8,3,4,18,18] 0
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 53380652 [2,10,11,10,16,0] 1
  (RankTree.node 53063099 [2,8,3,5,3,13] 1
  (RankTree.node 53063057 [2,8,3,5,1,9] 1
  (RankTree.node 53063056 [2,8,3,5,1,8] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53063097 [2,8,3,5,3,11] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53063914 [2,8,3,7,8,11] 1
  (RankTree.node 53063100 [2,8,3,5,3,14] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53063916 [2,8,3,7,8,13] 1
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 53381450 [2,10,11,13,1,0] 0
  (RankTree.node 53380695 [2,10,11,10,18,5] 1
  (RankTree.node 53380654 [2,10,11,10,16,2] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53380697 [2,10,11,10,18,7] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53381453 [2,10,11,13,1,3] 4
  (RankTree.node 53381451 [2,10,11,13,1,1] 4
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53381493 [2,10,11,13,3,5] 4
  RankTree.empty
  RankTree.empty))))))
  (RankTree.node 59049282 [4,16,2,0,7,18] 0
  (RankTree.node 53691015 [2,12,18,15,10,17] 1
  (RankTree.node 53397011 [2,10,13,18,3,0] 0
  (RankTree.node 53396215 [2,10,13,15,18,2] 1
  (RankTree.node 53396173 [2,10,13,15,15,17] 1
  (RankTree.node 53396171 [2,10,13,15,15,15] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53396213 [2,10,13,15,18,0] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53396970 [2,10,13,18,0,16] 0
  (RankTree.node 53396969 [2,10,13,18,0,15] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53396972 [2,10,13,18,0,18] 0
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 53676313 [2,12,16,12,16,2] 1
  (RankTree.node 53397014 [2,10,13,18,3,3] 0
  (RankTree.node 53397012 [2,10,13,18,3,1] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53676311 [2,12,16,12,16,0] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53676356 [2,12,16,12,18,7] 1
  (RankTree.node 53676354 [2,12,16,12,18,5] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53691013 [2,12,18,15,10,15] 1
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 54214408 [2,17,0,2,7,17] 1
  (RankTree.node 53691832 [2,12,18,17,15,17] 1
  (RankTree.node 53691057 [2,12,18,15,13,2] 1
  (RankTree.node 53691055 [2,12,18,15,13,0] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53691830 [2,12,18,17,15,15] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53691874 [2,12,18,17,18,2] 0
  (RankTree.node 53691872 [2,12,18,17,18,0] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 54214406 [2,17,0,2,7,15] 1
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 59049195 [4,16,2,0,3,7] 2
  (RankTree.node 54214417 [2,17,0,2,8,7] 1
  (RankTree.node 54214415 [2,17,0,2,8,5] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59049191 [4,16,2,0,3,3] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59049277 [4,16,2,0,7,13] 2
  (RankTree.node 59049196 [4,16,2,0,3,8] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59049281 [4,16,2,0,7,17] 2
  RankTree.empty
  RankTree.empty)))))
  (RankTree.node 59585189 [5,1,4,2,17,11] 2
  (RankTree.node 59080317 [4,16,6,10,7,7] 2
  (RankTree.node 59080228 [4,16,6,10,2,13] 2
  (RankTree.node 59080152 [4,16,6,9,17,13] 2
  (RankTree.node 59080151 [4,16,6,9,17,12] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59080156 [4,16,6,9,17,17] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59080233 [4,16,6,10,2,18] 2
  (RankTree.node 59080232 [4,16,6,10,2,17] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59080313 [4,16,6,10,7,3] 2
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 59081951 [4,16,6,14,17,7] 2
  (RankTree.node 59081946 [4,16,6,14,17,2] 2
  (RankTree.node 59080318 [4,16,6,10,7,8] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59081947 [4,16,6,14,17,3] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59585107 [5,1,4,2,13,5] 2
  (RankTree.node 59585103 [5,1,4,2,13,1] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59585108 [5,1,4,2,13,6] 2
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 59616140 [5,1,8,12,12,11] 2
  (RankTree.node 59586719 [5,1,4,7,3,2] 5
  (RankTree.node 59585194 [5,1,4,2,17,16] 2
  (RankTree.node 59585193 [5,1,4,2,17,15] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59586718 [5,1,4,7,3,1] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59586804 [5,1,4,7,7,11] 5
  (RankTree.node 59586723 [5,1,4,7,3,6] 5
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59586805 [5,1,4,7,7,12] 5
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 59616229 [5,1,8,12,17,5] 2
  (RankTree.node 59616145 [5,1,8,12,12,16] 2
  (RankTree.node 59616144 [5,1,8,12,12,15] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59616225 [5,1,8,12,17,1] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59617755 [5,1,8,17,2,11] 1
  (RankTree.node 59616230 [5,1,8,12,17,6] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59617756 [5,1,8,17,2,12] 1
  RankTree.empty
  RankTree.empty)))))))
  (RankTree.node 72124478 [10,2,8,5,15,3] 3
  (RankTree.node 61849172 [5,18,11,4,6,11] 0
  (RankTree.node 60207458 [5,5,18,16,12,11] 2
  (RankTree.node 60176511 [5,5,14,6,17,15] 2
  (RankTree.node 60176421 [5,5,14,6,13,1] 2
  (RankTree.node 59617841 [5,1,8,17,7,2] 1
  (RankTree.node 59617840 [5,1,8,17,7,1] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59617845 [5,1,8,17,7,6] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 60176426 [5,5,14,6,13,6] 2
  (RankTree.node 60176425 [5,5,14,6,13,5] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 60176507 [5,5,14,6,17,11] 2
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 60205829 [5,5,18,12,2,16] 2
  (RankTree.node 60205824 [5,5,18,12,2,11] 2
  (RankTree.node 60176512 [5,5,14,6,17,16] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 60205825 [5,5,18,12,2,12] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 60205910 [5,5,18,12,7,2] 2
  (RankTree.node 60205909 [5,5,18,12,7,1] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 60205914 [5,5,18,12,7,6] 2
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 61259487 [5,14,1,4,16,10] 2
  (RankTree.node 60207547 [5,5,18,16,17,5] 1
  (RankTree.node 60207463 [5,5,18,16,12,16] 2
  (RankTree.node 60207462 [5,5,18,16,12,15] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 60207543 [5,5,18,16,17,1] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 61259468 [5,14,1,4,15,10] 2
  (RankTree.node 60207548 [5,5,18,16,17,6] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 61259472 [5,14,1,4,15,14] 2
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 61849152 [5,18,11,4,5,10] 0
  (RankTree.node 61259492 [5,14,1,4,16,15] 2
  (RankTree.node 61259491 [5,14,1,4,16,14] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 61849151 [5,18,11,4,5,9] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 61849157 [5,18,11,4,5,15] 0
  (RankTree.node 61849156 [5,18,11,4,5,14] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 61849171 [5,18,11,4,6,10] 0
  RankTree.empty
  RankTree.empty)))))
  (RankTree.node 70990770 [9,12,14,0,6,6] 3
  (RankTree.node 70929039 [9,12,5,0,6,6] 3
  (RankTree.node 61850952 [5,18,11,9,5,5] 0
  (RankTree.node 61850947 [5,18,11,9,5,0] 0
  (RankTree.node 61849176 [5,18,11,4,6,15] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 61850951 [5,18,11,9,5,4] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 61850967 [5,18,11,9,6,1] 0
  (RankTree.node 61850966 [5,18,11,9,6,0] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 61850971 [5,18,11,9,6,5] 0
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 70929210 [9,12,5,0,15,6] 3
  (RankTree.node 70929048 [9,12,5,0,6,15] 3
  (RankTree.node 70929040 [9,12,5,0,6,7] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 70929049 [9,12,5,0,6,16] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 70929219 [9,12,5,0,15,15] 3
  (RankTree.node 70929211 [9,12,5,0,15,7] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 70929220 [9,12,5,0,15,16] 1
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 70994190 [9,12,14,9,15,6] 3
  (RankTree.node 70990941 [9,12,14,0,15,6] 3
  (RankTree.node 70990779 [9,12,14,0,6,15] 3
  (RankTree.node 70990771 [9,12,14,0,6,7] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 70990780 [9,12,14,0,6,16] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 70990950 [9,12,14,0,15,15] 3
  (RankTree.node 70990942 [9,12,14,0,15,7] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 70990951 [9,12,14,0,15,16] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 72124307 [10,2,8,5,6,3] 3
  (RankTree.node 70994199 [9,12,14,9,15,15] 3
  (RankTree.node 70994191 [9,12,14,9,15,7] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 70994200 [9,12,14,9,15,16] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 72124316 [10,2,8,5,6,12] 4
  (RankTree.node 72124308 [10,2,8,5,6,4] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72124317 [10,2,8,5,6,13] 4
  RankTree.empty
  RankTree.empty))))))
  (RankTree.node 73300625 [10,11,8,14,15,12] 3
  (RankTree.node 72186218 [10,2,17,5,15,12] 3
  (RankTree.node 72127727 [10,2,8,14,15,3] 6
  (RankTree.node 72127556 [10,2,8,14,6,3] 2
  (RankTree.node 72124487 [10,2,8,5,15,12] 3
  (RankTree.node 72124479 [10,2,8,5,15,4] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72124488 [10,2,8,5,15,13] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 72127565 [10,2,8,14,6,12] 6
  (RankTree.node 72127557 [10,2,8,14,6,4] 6
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72127566 [10,2,8,14,6,13] 6
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 72186047 [10,2,17,5,6,12] 3
  (RankTree.node 72186038 [10,2,17,5,6,3] 3
  (RankTree.node 72127728 [10,2,8,14,15,4] 6
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72186039 [10,2,17,5,6,4] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 72186209 [10,2,17,5,15,3] 3
  (RankTree.node 72186048 [10,2,17,5,6,13] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72186210 [10,2,17,5,15,4] 3
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 72189467 [10,2,17,14,15,12] 2
  (RankTree.node 72189296 [10,2,17,14,6,12] 2
  (RankTree.node 72189287 [10,2,17,14,6,3] 2
  (RankTree.node 72186219 [10,2,17,5,15,13] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72189288 [10,2,17,14,6,4] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 72189458 [10,2,17,14,15,3] 2
  (RankTree.node 72189297 [10,2,17,14,6,13] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72189459 [10,2,17,14,15,4] 2
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 73300454 [10,11,8,14,6,12] 3
  (RankTree.node 73300445 [10,11,8,14,6,3] 3
  (RankTree.node 72189468 [10,2,17,14,15,13] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 73300446 [10,11,8,14,6,4] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 73300616 [10,11,8,14,15,3] 3
  (RankTree.node 73300455 [10,11,8,14,6,13] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 73300617 [10,11,8,14,15,4] 3
  RankTree.empty
  RankTree.empty)))))
  (RankTree.node 73362356 [10,11,17,14,15,12] 2
  (RankTree.node 73359107 [10,11,17,5,15,12] 3
  (RankTree.node 73358936 [10,11,17,5,6,12] 3
  (RankTree.node 73358927 [10,11,17,5,6,3] 3
  (RankTree.node 73300626 [10,11,8,14,15,13] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 73358928 [10,11,17,5,6,4] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 73359098 [10,11,17,5,15,3] 3
  (RankTree.node 73358937 [10,11,17,5,6,13] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 73359099 [10,11,17,5,15,4] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 73362185 [10,11,17,14,6,12] 3
  (RankTree.node 73362176 [10,11,17,14,6,3] 3
  (RankTree.node 73359108 [10,11,17,5,15,13] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 73362177 [10,11,17,14,6,4] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 73362347 [10,11,17,14,15,3] 2
  (RankTree.node 73362186 [10,11,17,14,6,13] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 73362348 [10,11,17,14,15,4] 2
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 75349622 [11,8,3,9,13,11] 3
  (RankTree.node 75349583 [11,8,3,9,11,10] 3
  (RankTree.node 75349574 [11,8,3,9,11,1] 3
  (RankTree.node 73362357 [10,11,17,14,15,13] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 75349582 [11,8,3,9,11,9] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 75349613 [11,8,3,9,13,2] 3
  (RankTree.node 75349612 [11,8,3,9,13,1] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 75349621 [11,8,3,9,13,10] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 76522501 [11,17,3,9,13,1] 1
  (RankTree.node 76522471 [11,17,3,9,11,9] 1
  (RankTree.node 76522463 [11,17,3,9,11,1] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 76522472 [11,17,3,9,11,10] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 76522510 [11,17,3,9,13,10] 1
  (RankTree.node 76522502 [11,17,3,9,13,2] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 76522511 [11,17,3,9,13,11] 1
  RankTree.empty
  RankTree.empty))))))))

private theorem row_000 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,0,10,0,5] 0 = true := by
  decide

private theorem row_001 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,0,10,0,6] 0 = true := by
  decide

private theorem row_002 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,0,10,0,7] 0 = true := by
  decide

private theorem row_003 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,0,10,1,8] 0 = true := by
  decide

private theorem row_004 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,0,10,1,9] 0 = true := by
  decide

private theorem row_005 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,1,12,8,17] 0 = true := by
  decide

private theorem row_006 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,1,12,8,18] 0 = true := by
  decide

private theorem row_007 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,1,12,10,2] 0 = true := by
  decide

private theorem row_008 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,1,12,10,3] 0 = true := by
  decide

private theorem row_009 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,1,12,10,4] 0 = true := by
  decide

private theorem row_010 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,1,12,10,9] 0 = true := by
  decide

private theorem row_011 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,1,12,11,5] 0 = true := by
  decide

private theorem row_012 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,1,12,11,6] 0 = true := by
  decide

private theorem row_013 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,1,13,13,15] 0 = true := by
  decide

private theorem row_014 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,4,1,13,13,16] 0 = true := by
  decide

private theorem row_015 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,5,15,7,10] 0 = true := by
  decide

private theorem row_016 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,5,15,7,11] 0 = true := by
  decide

private theorem row_017 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,5,15,8,12] 0 = true := by
  decide

private theorem row_018 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,5,15,8,13] 0 = true := by
  decide

private theorem row_019 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,5,16,10,0] 0 = true := by
  decide

private theorem row_020 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,5,16,10,1] 0 = true := by
  decide

private theorem row_021 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,5,16,11,2] 0 = true := by
  decide

private theorem row_022 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,6,17,17,7] 0 = true := by
  decide

private theorem row_023 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,6,17,17,8] 0 = true := by
  decide

private theorem row_024 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,6,17,18,9] 0 = true := by
  decide

private theorem row_025 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,5,6,17,18,10] 0 = true := by
  decide

private theorem row_026 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,6,8,6,8,0] 0 = true := by
  decide

private theorem row_027 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,6,8,6,8,1] 0 = true := by
  decide

private theorem row_028 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,6,8,6,9,2] 0 = true := by
  decide

private theorem row_029 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,6,8,6,9,3] 0 = true := by
  decide

private theorem row_030 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,6,9,7,15,7] 0 = true := by
  decide

private theorem row_031 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,6,9,7,15,8] 0 = true := by
  decide

private theorem row_032 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,6,9,7,16,9] 0 = true := by
  decide

private theorem row_033 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,6,9,7,16,10] 0 = true := by
  decide

private theorem row_034 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,6,9,8,17,17] 0 = true := by
  decide

private theorem row_035 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,6,9,8,17,18] 0 = true := by
  decide

private theorem row_036 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,8,10,0,13,17] 0 = true := by
  decide

private theorem row_037 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,8,10,0,13,18] 0 = true := by
  decide

private theorem row_038 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,8,10,0,14,2] 0 = true := by
  decide

private theorem row_039 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,8,10,0,14,3] 0 = true := by
  decide

private theorem row_040 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,1,0,1,11] 1 = true := by
  decide

private theorem row_041 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,1,0,1,13] 1 = true := by
  decide

private theorem row_042 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,1,0,1,14] 1 = true := by
  decide

private theorem row_043 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,1,0,3,16] 1 = true := by
  decide

private theorem row_044 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,1,0,3,18] 1 = true := by
  decide

private theorem row_045 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,4,18,15] 1 = true := by
  decide

private theorem row_046 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,4,18,16] 1 = true := by
  decide

private theorem row_047 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,4,18,18] 0 = true := by
  decide

private theorem row_048 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,5,1,6] 1 = true := by
  decide

private theorem row_049 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,5,1,8] 1 = true := by
  decide

private theorem row_050 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,5,1,9] 1 = true := by
  decide

private theorem row_051 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,5,3,11] 1 = true := by
  decide

private theorem row_052 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,5,3,13] 1 = true := by
  decide

private theorem row_053 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,5,3,14] 1 = true := by
  decide

private theorem row_054 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,7,8,11] 1 = true := by
  decide

private theorem row_055 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,8,3,7,8,13] 1 = true := by
  decide

private theorem row_056 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,11,10,16,0] 1 = true := by
  decide

private theorem row_057 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,11,10,16,2] 1 = true := by
  decide

private theorem row_058 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,11,10,18,5] 1 = true := by
  decide

private theorem row_059 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,11,10,18,7] 1 = true := by
  decide

private theorem row_060 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,11,13,1,0] 0 = true := by
  decide

private theorem row_061 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,11,13,1,1] 4 = true := by
  decide

private theorem row_062 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,11,13,1,3] 4 = true := by
  decide

private theorem row_063 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,11,13,3,5] 4 = true := by
  decide

private theorem row_064 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,11,13,3,6] 4 = true := by
  decide

private theorem row_065 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,13,15,15,15] 1 = true := by
  decide

private theorem row_066 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,13,15,15,17] 1 = true := by
  decide

private theorem row_067 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,13,15,18,0] 1 = true := by
  decide

private theorem row_068 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,13,15,18,2] 1 = true := by
  decide

private theorem row_069 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,13,18,0,15] 0 = true := by
  decide

private theorem row_070 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,13,18,0,16] 0 = true := by
  decide

private theorem row_071 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,13,18,0,18] 0 = true := by
  decide

private theorem row_072 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,13,18,3,0] 0 = true := by
  decide

private theorem row_073 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,13,18,3,1] 0 = true := by
  decide

private theorem row_074 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,10,13,18,3,3] 0 = true := by
  decide

private theorem row_075 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,16,12,16,0] 1 = true := by
  decide

private theorem row_076 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,16,12,16,2] 1 = true := by
  decide

private theorem row_077 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,16,12,18,5] 1 = true := by
  decide

private theorem row_078 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,16,12,18,7] 1 = true := by
  decide

private theorem row_079 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,18,15,10,15] 1 = true := by
  decide

private theorem row_080 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,18,15,10,17] 1 = true := by
  decide

private theorem row_081 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,18,15,13,0] 1 = true := by
  decide

private theorem row_082 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,18,15,13,2] 1 = true := by
  decide

private theorem row_083 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,18,17,15,15] 1 = true := by
  decide

private theorem row_084 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,18,17,15,17] 1 = true := by
  decide

private theorem row_085 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,18,17,18,0] 0 = true := by
  decide

private theorem row_086 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,12,18,17,18,2] 0 = true := by
  decide

private theorem row_087 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,17,0,2,7,15] 1 = true := by
  decide

private theorem row_088 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,17,0,2,7,17] 1 = true := by
  decide

private theorem row_089 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,17,0,2,8,5] 1 = true := by
  decide

private theorem row_090 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,17,0,2,8,7] 1 = true := by
  decide

private theorem row_091 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,2,0,3,3] 2 = true := by
  decide

private theorem row_092 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,2,0,3,7] 2 = true := by
  decide

private theorem row_093 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,2,0,3,8] 2 = true := by
  decide

private theorem row_094 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,2,0,7,13] 2 = true := by
  decide

private theorem row_095 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,2,0,7,17] 2 = true := by
  decide

private theorem row_096 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,2,0,7,18] 0 = true := by
  decide

private theorem row_097 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,9,17,12] 2 = true := by
  decide

private theorem row_098 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,9,17,13] 2 = true := by
  decide

private theorem row_099 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,9,17,17] 1 = true := by
  decide

private theorem row_100 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,10,2,13] 2 = true := by
  decide

private theorem row_101 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,10,2,17] 2 = true := by
  decide

private theorem row_102 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,10,2,18] 2 = true := by
  decide

private theorem row_103 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,10,7,3] 2 = true := by
  decide

private theorem row_104 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,10,7,7] 2 = true := by
  decide

private theorem row_105 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,10,7,8] 2 = true := by
  decide

private theorem row_106 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,14,17,2] 2 = true := by
  decide

private theorem row_107 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,14,17,3] 2 = true := by
  decide

private theorem row_108 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,16,6,14,17,7] 2 = true := by
  decide

private theorem row_109 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,2,13,1] 2 = true := by
  decide

private theorem row_110 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,2,13,5] 2 = true := by
  decide

private theorem row_111 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,2,13,6] 2 = true := by
  decide

private theorem row_112 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,2,17,11] 2 = true := by
  decide

private theorem row_113 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,2,17,15] 2 = true := by
  decide

private theorem row_114 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,2,17,16] 2 = true := by
  decide

private theorem row_115 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,7,3,1] 1 = true := by
  decide

private theorem row_116 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,7,3,2] 5 = true := by
  decide

private theorem row_117 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,7,3,6] 5 = true := by
  decide

private theorem row_118 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,7,7,11] 5 = true := by
  decide

private theorem row_119 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,4,7,7,12] 5 = true := by
  decide

private theorem row_120 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,12,12,11] 2 = true := by
  decide

private theorem row_121 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,12,12,15] 2 = true := by
  decide

private theorem row_122 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,12,12,16] 2 = true := by
  decide

private theorem row_123 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,12,17,1] 2 = true := by
  decide

private theorem row_124 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,12,17,5] 2 = true := by
  decide

private theorem row_125 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,12,17,6] 2 = true := by
  decide

private theorem row_126 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,17,2,11] 1 = true := by
  decide

private theorem row_127 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,17,2,12] 1 = true := by
  decide

private theorem row_128 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,17,2,16] 1 = true := by
  decide

private theorem row_129 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,17,7,1] 1 = true := by
  decide

private theorem row_130 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,17,7,2] 1 = true := by
  decide

private theorem row_131 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,1,8,17,7,6] 1 = true := by
  decide

private theorem row_132 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,14,6,13,1] 2 = true := by
  decide

private theorem row_133 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,14,6,13,5] 2 = true := by
  decide

private theorem row_134 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,14,6,13,6] 2 = true := by
  decide

private theorem row_135 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,14,6,17,11] 2 = true := by
  decide

private theorem row_136 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,14,6,17,15] 2 = true := by
  decide

private theorem row_137 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,14,6,17,16] 2 = true := by
  decide

private theorem row_138 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,12,2,11] 2 = true := by
  decide

private theorem row_139 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,12,2,12] 2 = true := by
  decide

private theorem row_140 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,12,2,16] 2 = true := by
  decide

private theorem row_141 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,12,7,1] 2 = true := by
  decide

private theorem row_142 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,12,7,2] 2 = true := by
  decide

private theorem row_143 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,12,7,6] 2 = true := by
  decide

private theorem row_144 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,16,12,11] 2 = true := by
  decide

private theorem row_145 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,16,12,15] 2 = true := by
  decide

private theorem row_146 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,16,12,16] 2 = true := by
  decide

private theorem row_147 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,16,17,1] 1 = true := by
  decide

private theorem row_148 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,16,17,5] 1 = true := by
  decide

private theorem row_149 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,5,18,16,17,6] 1 = true := by
  decide

private theorem row_150 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,14,1,4,15,10] 2 = true := by
  decide

private theorem row_151 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,14,1,4,15,14] 2 = true := by
  decide

private theorem row_152 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,14,1,4,16,10] 2 = true := by
  decide

private theorem row_153 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,14,1,4,16,14] 2 = true := by
  decide

private theorem row_154 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,14,1,4,16,15] 2 = true := by
  decide

private theorem row_155 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,4,5,9] 0 = true := by
  decide

private theorem row_156 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,4,5,10] 0 = true := by
  decide

private theorem row_157 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,4,5,14] 0 = true := by
  decide

private theorem row_158 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,4,5,15] 0 = true := by
  decide

private theorem row_159 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,4,6,10] 0 = true := by
  decide

private theorem row_160 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,4,6,11] 0 = true := by
  decide

private theorem row_161 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,4,6,15] 0 = true := by
  decide

private theorem row_162 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,9,5,0] 0 = true := by
  decide

private theorem row_163 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,9,5,4] 0 = true := by
  decide

private theorem row_164 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,9,5,5] 0 = true := by
  decide

private theorem row_165 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,9,6,0] 0 = true := by
  decide

private theorem row_166 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,9,6,1] 0 = true := by
  decide

private theorem row_167 :
    checkRow rankTree SevenColumn.prefixPredecessors [5,18,11,9,6,5] 0 = true := by
  decide

private theorem row_168 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,5,0,6,6] 3 = true := by
  decide

private theorem row_169 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,5,0,6,7] 3 = true := by
  decide

private theorem row_170 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,5,0,6,15] 3 = true := by
  decide

private theorem row_171 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,5,0,6,16] 3 = true := by
  decide

private theorem row_172 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,5,0,15,6] 3 = true := by
  decide

private theorem row_173 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,5,0,15,7] 3 = true := by
  decide

private theorem row_174 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,5,0,15,15] 3 = true := by
  decide

private theorem row_175 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,5,0,15,16] 1 = true := by
  decide

private theorem row_176 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,0,6,6] 3 = true := by
  decide

private theorem row_177 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,0,6,7] 3 = true := by
  decide

private theorem row_178 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,0,6,15] 3 = true := by
  decide

private theorem row_179 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,0,6,16] 3 = true := by
  decide

private theorem row_180 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,0,15,6] 3 = true := by
  decide

private theorem row_181 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,0,15,7] 3 = true := by
  decide

private theorem row_182 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,0,15,15] 3 = true := by
  decide

private theorem row_183 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,0,15,16] 3 = true := by
  decide

private theorem row_184 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,9,15,6] 3 = true := by
  decide

private theorem row_185 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,9,15,7] 3 = true := by
  decide

private theorem row_186 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,9,15,15] 3 = true := by
  decide

private theorem row_187 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,12,14,9,15,16] 3 = true := by
  decide

private theorem row_188 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,5,6,3] 3 = true := by
  decide

private theorem row_189 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,5,6,4] 3 = true := by
  decide

private theorem row_190 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,5,6,12] 4 = true := by
  decide

private theorem row_191 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,5,6,13] 4 = true := by
  decide

private theorem row_192 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,5,15,3] 3 = true := by
  decide

private theorem row_193 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,5,15,4] 3 = true := by
  decide

private theorem row_194 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,5,15,12] 3 = true := by
  decide

private theorem row_195 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,5,15,13] 3 = true := by
  decide

private theorem row_196 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,14,6,3] 2 = true := by
  decide

private theorem row_197 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,14,6,4] 6 = true := by
  decide

private theorem row_198 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,14,6,12] 6 = true := by
  decide

private theorem row_199 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,14,6,13] 6 = true := by
  decide

private theorem row_200 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,14,15,3] 6 = true := by
  decide

private theorem row_201 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,8,14,15,4] 6 = true := by
  decide

private theorem row_202 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,5,6,3] 3 = true := by
  decide

private theorem row_203 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,5,6,4] 3 = true := by
  decide

private theorem row_204 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,5,6,12] 3 = true := by
  decide

private theorem row_205 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,5,6,13] 3 = true := by
  decide

private theorem row_206 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,5,15,3] 3 = true := by
  decide

private theorem row_207 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,5,15,4] 3 = true := by
  decide

private theorem row_208 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,5,15,12] 3 = true := by
  decide

private theorem row_209 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,5,15,13] 3 = true := by
  decide

private theorem row_210 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,14,6,3] 2 = true := by
  decide

private theorem row_211 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,14,6,4] 2 = true := by
  decide

private theorem row_212 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,14,6,12] 2 = true := by
  decide

private theorem row_213 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,14,6,13] 2 = true := by
  decide

private theorem row_214 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,14,15,3] 2 = true := by
  decide

private theorem row_215 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,14,15,4] 2 = true := by
  decide

private theorem row_216 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,14,15,12] 2 = true := by
  decide

private theorem row_217 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,2,17,14,15,13] 2 = true := by
  decide

private theorem row_218 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,8,14,6,3] 3 = true := by
  decide

private theorem row_219 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,8,14,6,4] 3 = true := by
  decide

private theorem row_220 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,8,14,6,12] 3 = true := by
  decide

private theorem row_221 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,8,14,6,13] 3 = true := by
  decide

private theorem row_222 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,8,14,15,3] 3 = true := by
  decide

private theorem row_223 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,8,14,15,4] 3 = true := by
  decide

private theorem row_224 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,8,14,15,12] 3 = true := by
  decide

private theorem row_225 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,8,14,15,13] 3 = true := by
  decide

private theorem row_226 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,5,6,3] 3 = true := by
  decide

private theorem row_227 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,5,6,4] 3 = true := by
  decide

private theorem row_228 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,5,6,12] 3 = true := by
  decide

private theorem row_229 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,5,6,13] 3 = true := by
  decide

private theorem row_230 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,5,15,3] 3 = true := by
  decide

private theorem row_231 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,5,15,4] 3 = true := by
  decide

private theorem row_232 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,5,15,12] 3 = true := by
  decide

private theorem row_233 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,5,15,13] 3 = true := by
  decide

private theorem row_234 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,14,6,3] 3 = true := by
  decide

private theorem row_235 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,14,6,4] 3 = true := by
  decide

private theorem row_236 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,14,6,12] 3 = true := by
  decide

private theorem row_237 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,14,6,13] 3 = true := by
  decide

private theorem row_238 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,14,15,3] 2 = true := by
  decide

private theorem row_239 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,14,15,4] 2 = true := by
  decide

private theorem row_240 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,14,15,12] 2 = true := by
  decide

private theorem row_241 :
    checkRow rankTree SevenColumn.prefixPredecessors [10,11,17,14,15,13] 2 = true := by
  decide

private theorem row_242 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,8,3,9,11,1] 3 = true := by
  decide

private theorem row_243 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,8,3,9,11,9] 3 = true := by
  decide

private theorem row_244 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,8,3,9,11,10] 3 = true := by
  decide

private theorem row_245 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,8,3,9,13,1] 3 = true := by
  decide

private theorem row_246 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,8,3,9,13,2] 3 = true := by
  decide

private theorem row_247 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,8,3,9,13,10] 3 = true := by
  decide

private theorem row_248 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,8,3,9,13,11] 3 = true := by
  decide

private theorem row_249 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,17,3,9,11,1] 1 = true := by
  decide

private theorem row_250 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,17,3,9,11,9] 1 = true := by
  decide

private theorem row_251 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,17,3,9,11,10] 1 = true := by
  decide

private theorem row_252 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,17,3,9,13,1] 1 = true := by
  decide

private theorem row_253 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,17,3,9,13,2] 1 = true := by
  decide

private theorem row_254 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,17,3,9,13,10] 1 = true := by
  decide

private theorem row_255 :
    checkRow rankTree SevenColumn.prefixPredecessors [11,17,3,9,13,11] 1 = true := by
  decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, row_000, True.intro⟩, row_001, True.intro⟩, row_002, ⟨True.intro, row_003, True.intro⟩⟩, row_004, ⟨⟨True.intro, row_005, True.intro⟩, row_006, ⟨True.intro, row_007, True.intro⟩⟩⟩, row_008, ⟨⟨⟨True.intro, row_009, True.intro⟩, row_010, ⟨True.intro, row_011, True.intro⟩⟩, row_012, ⟨⟨True.intro, row_013, True.intro⟩, row_014, ⟨True.intro, row_015, True.intro⟩⟩⟩⟩, row_016, ⟨⟨⟨⟨True.intro, row_017, True.intro⟩, row_018, ⟨True.intro, row_019, True.intro⟩⟩, row_020, ⟨⟨True.intro, row_021, True.intro⟩, row_022, ⟨True.intro, row_023, True.intro⟩⟩⟩, row_024, ⟨⟨⟨True.intro, row_025, True.intro⟩, row_026, ⟨True.intro, row_027, True.intro⟩⟩, row_028, ⟨⟨True.intro, row_029, True.intro⟩, row_030, ⟨True.intro, row_031, True.intro⟩⟩⟩⟩⟩, row_032, ⟨⟨⟨⟨⟨True.intro, row_033, True.intro⟩, row_034, ⟨True.intro, row_035, True.intro⟩⟩, row_036, ⟨⟨True.intro, row_037, True.intro⟩, row_038, ⟨True.intro, row_039, True.intro⟩⟩⟩, row_040, ⟨⟨⟨True.intro, row_041, True.intro⟩, row_042, ⟨True.intro, row_043, True.intro⟩⟩, row_044, ⟨⟨True.intro, row_045, True.intro⟩, row_046, ⟨True.intro, row_047, True.intro⟩⟩⟩⟩, row_048, ⟨⟨⟨⟨True.intro, row_049, True.intro⟩, row_050, ⟨True.intro, row_051, True.intro⟩⟩, row_052, ⟨⟨True.intro, row_053, True.intro⟩, row_054, ⟨True.intro, row_055, True.intro⟩⟩⟩, row_056, ⟨⟨⟨True.intro, row_057, True.intro⟩, row_058, ⟨True.intro, row_059, True.intro⟩⟩, row_060, ⟨⟨True.intro, row_061, True.intro⟩, row_062, ⟨True.intro, row_063, True.intro⟩⟩⟩⟩⟩⟩, row_064, ⟨⟨⟨⟨⟨⟨True.intro, row_065, True.intro⟩, row_066, ⟨True.intro, row_067, True.intro⟩⟩, row_068, ⟨⟨True.intro, row_069, True.intro⟩, row_070, ⟨True.intro, row_071, True.intro⟩⟩⟩, row_072, ⟨⟨⟨True.intro, row_073, True.intro⟩, row_074, ⟨True.intro, row_075, True.intro⟩⟩, row_076, ⟨⟨True.intro, row_077, True.intro⟩, row_078, ⟨True.intro, row_079, True.intro⟩⟩⟩⟩, row_080, ⟨⟨⟨⟨True.intro, row_081, True.intro⟩, row_082, ⟨True.intro, row_083, True.intro⟩⟩, row_084, ⟨⟨True.intro, row_085, True.intro⟩, row_086, ⟨True.intro, row_087, True.intro⟩⟩⟩, row_088, ⟨⟨⟨True.intro, row_089, True.intro⟩, row_090, ⟨True.intro, row_091, True.intro⟩⟩, row_092, ⟨⟨True.intro, row_093, True.intro⟩, row_094, ⟨True.intro, row_095, True.intro⟩⟩⟩⟩⟩, row_096, ⟨⟨⟨⟨⟨True.intro, row_097, True.intro⟩, row_098, ⟨True.intro, row_099, True.intro⟩⟩, row_100, ⟨⟨True.intro, row_101, True.intro⟩, row_102, ⟨True.intro, row_103, True.intro⟩⟩⟩, row_104, ⟨⟨⟨True.intro, row_105, True.intro⟩, row_106, ⟨True.intro, row_107, True.intro⟩⟩, row_108, ⟨⟨True.intro, row_109, True.intro⟩, row_110, ⟨True.intro, row_111, True.intro⟩⟩⟩⟩, row_112, ⟨⟨⟨⟨True.intro, row_113, True.intro⟩, row_114, ⟨True.intro, row_115, True.intro⟩⟩, row_116, ⟨⟨True.intro, row_117, True.intro⟩, row_118, ⟨True.intro, row_119, True.intro⟩⟩⟩, row_120, ⟨⟨⟨True.intro, row_121, True.intro⟩, row_122, ⟨True.intro, row_123, True.intro⟩⟩, row_124, ⟨⟨True.intro, row_125, True.intro⟩, row_126, ⟨True.intro, row_127, True.intro⟩⟩⟩⟩⟩⟩⟩, row_128, ⟨⟨⟨⟨⟨⟨⟨True.intro, row_129, True.intro⟩, row_130, ⟨True.intro, row_131, True.intro⟩⟩, row_132, ⟨⟨True.intro, row_133, True.intro⟩, row_134, ⟨True.intro, row_135, True.intro⟩⟩⟩, row_136, ⟨⟨⟨True.intro, row_137, True.intro⟩, row_138, ⟨True.intro, row_139, True.intro⟩⟩, row_140, ⟨⟨True.intro, row_141, True.intro⟩, row_142, ⟨True.intro, row_143, True.intro⟩⟩⟩⟩, row_144, ⟨⟨⟨⟨True.intro, row_145, True.intro⟩, row_146, ⟨True.intro, row_147, True.intro⟩⟩, row_148, ⟨⟨True.intro, row_149, True.intro⟩, row_150, ⟨True.intro, row_151, True.intro⟩⟩⟩, row_152, ⟨⟨⟨True.intro, row_153, True.intro⟩, row_154, ⟨True.intro, row_155, True.intro⟩⟩, row_156, ⟨⟨True.intro, row_157, True.intro⟩, row_158, ⟨True.intro, row_159, True.intro⟩⟩⟩⟩⟩, row_160, ⟨⟨⟨⟨⟨True.intro, row_161, True.intro⟩, row_162, ⟨True.intro, row_163, True.intro⟩⟩, row_164, ⟨⟨True.intro, row_165, True.intro⟩, row_166, ⟨True.intro, row_167, True.intro⟩⟩⟩, row_168, ⟨⟨⟨True.intro, row_169, True.intro⟩, row_170, ⟨True.intro, row_171, True.intro⟩⟩, row_172, ⟨⟨True.intro, row_173, True.intro⟩, row_174, ⟨True.intro, row_175, True.intro⟩⟩⟩⟩, row_176, ⟨⟨⟨⟨True.intro, row_177, True.intro⟩, row_178, ⟨True.intro, row_179, True.intro⟩⟩, row_180, ⟨⟨True.intro, row_181, True.intro⟩, row_182, ⟨True.intro, row_183, True.intro⟩⟩⟩, row_184, ⟨⟨⟨True.intro, row_185, True.intro⟩, row_186, ⟨True.intro, row_187, True.intro⟩⟩, row_188, ⟨⟨True.intro, row_189, True.intro⟩, row_190, ⟨True.intro, row_191, True.intro⟩⟩⟩⟩⟩⟩, row_192, ⟨⟨⟨⟨⟨⟨True.intro, row_193, True.intro⟩, row_194, ⟨True.intro, row_195, True.intro⟩⟩, row_196, ⟨⟨True.intro, row_197, True.intro⟩, row_198, ⟨True.intro, row_199, True.intro⟩⟩⟩, row_200, ⟨⟨⟨True.intro, row_201, True.intro⟩, row_202, ⟨True.intro, row_203, True.intro⟩⟩, row_204, ⟨⟨True.intro, row_205, True.intro⟩, row_206, ⟨True.intro, row_207, True.intro⟩⟩⟩⟩, row_208, ⟨⟨⟨⟨True.intro, row_209, True.intro⟩, row_210, ⟨True.intro, row_211, True.intro⟩⟩, row_212, ⟨⟨True.intro, row_213, True.intro⟩, row_214, ⟨True.intro, row_215, True.intro⟩⟩⟩, row_216, ⟨⟨⟨True.intro, row_217, True.intro⟩, row_218, ⟨True.intro, row_219, True.intro⟩⟩, row_220, ⟨⟨True.intro, row_221, True.intro⟩, row_222, ⟨True.intro, row_223, True.intro⟩⟩⟩⟩⟩, row_224, ⟨⟨⟨⟨⟨True.intro, row_225, True.intro⟩, row_226, ⟨True.intro, row_227, True.intro⟩⟩, row_228, ⟨⟨True.intro, row_229, True.intro⟩, row_230, ⟨True.intro, row_231, True.intro⟩⟩⟩, row_232, ⟨⟨⟨True.intro, row_233, True.intro⟩, row_234, ⟨True.intro, row_235, True.intro⟩⟩, row_236, ⟨⟨True.intro, row_237, True.intro⟩, row_238, ⟨True.intro, row_239, True.intro⟩⟩⟩⟩, row_240, ⟨⟨⟨⟨True.intro, row_241, True.intro⟩, row_242, ⟨True.intro, row_243, True.intro⟩⟩, row_244, ⟨⟨True.intro, row_245, True.intro⟩, row_246, ⟨True.intro, row_247, True.intro⟩⟩⟩, row_248, ⟨⟨⟨True.intro, row_249, True.intro⟩, row_250, ⟨True.intro, row_251, True.intro⟩⟩, row_252, ⟨⟨True.intro, row_253, True.intro⟩, row_254, ⟨True.intro, row_255, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

private theorem checked_widths :
    rankTree.All (fun w _r => w.length = 6 ∧ w ≠ w.reverse) := by
  decide

def liftedRows : List (Word × Word) := [([18,16,13,5,15,4],[9,8,6,12,17,1]),([9,8,6,12,17,1],[4,14,2,16,8,0]),([4,14,2,16,8,0],[2,7,1,8,4,0]),([2,7,1,8,4,0],[1,3,10,13,11,9]),([18,16,13,5,15,13],[9,8,6,12,17,6]),([9,8,6,12,17,6],[4,14,2,16,8,3]),([4,14,2,16,8,3],[2,7,1,8,4,1]),([2,7,1,8,4,1],[1,3,10,13,11,10]),([18,16,13,5,15,5],[9,8,6,12,17,2]),([9,8,6,12,17,2],[4,14,2,16,8,1]),([4,14,2,16,8,1],[2,7,1,8,4,0]),([18,16,13,5,15,14],[9,8,6,12,17,6]),([18,16,13,5,15,6],[9,8,6,12,17,2]),([18,16,13,5,15,15],[9,8,6,12,17,7]),([9,8,6,12,17,7],[4,14,2,16,8,3])]

theorem checked_lifted_rows :
    liftedRows.all (fun item => decide
      (SevenColumn.prefixPredecessors item.1 = [item.2] ∧
       item.1.length = 6 ∧ item.2.length = 6)) = true := by
  decide

def forkCases : List (Word × List Word) := [([1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]])]

theorem checked_fork_rows :
    forkCases.all (fun item =>
      ((SevenColumn.prefixPredecessors item.1).all (fun w =>
        decide (w ∈ item.2) || checkBelow rankTree 7 w)) &&
      item.2.all (fun w => decide (w.length = 6 ∧ w[0]! = 10))) = true := by
  decide

def liftedCases : List (Word × Word × Word × Word × Word × List Word) := [([18,16,13,5,15,4],[9,8,6,12,17,1],[4,14,2,16,8,0],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,13],[9,8,6,12,17,6],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]]),([18,16,13,5,15,5],[9,8,6,12,17,2],[4,14,2,16,8,1],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,14],[9,8,6,12,17,6],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]]),([18,16,13,5,15,6],[9,8,6,12,17,2],[4,14,2,16,8,1],[2,7,1,8,4,0],[1,3,10,13,11,9],[[10,2,8,14,15,12],[10,11,8,5,6,3],[10,11,8,5,6,12],[10,11,8,5,15,3],[10,11,8,5,15,12]]),([18,16,13,5,15,15],[9,8,6,12,17,7],[4,14,2,16,8,3],[2,7,1,8,4,1],[1,3,10,13,11,10],[[10,2,8,14,15,13],[10,11,8,5,6,4],[10,11,8,5,6,13],[10,11,8,5,15,4],[10,11,8,5,15,13]])]

private theorem nonpal_width_seven (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (hne : wordPrefix q 6 ≠ (wordPrefix q 6).reverse) : 7 ≤ L := by
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hsix : L = 6 := by omega
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have hs2 := ha.2.2.2.1 2 (by omega)
    have he0 : q 0 = q 5 := by simpa only [hsix] using hs0
    have he1 : q 1 = q 4 := by simpa only [hsix] using hs1
    have he2 : q 2 = q 3 := by simpa only [hsix] using hs2
    apply False.elim
    apply hne
    change [q 0,q 1,q 2,q 3,q 4,q 5] = [q 5,q 4,q 3,q 2,q 1,q 0]
    rw [he0,he1,he2]

private theorem canonical_predecessor_six
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (hs : Canonical n e W) (ht : Canonical (step n) d L) (hL : 7 ≤ L) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 6 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      nextWidth (columnSum e W) W = L := by
  let q : Nat → Nat := columnSum e W
  have ha : Admissible W q := NormalizationBridge.canonical_admissible n e W hs
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W hs (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf ht
  have hW6 : 6 ≤ W := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q W) 6 = wordPrefix (columnSum d L) 6 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
        nextColumns q W 3,nextColumns q W 4,nextColumns q W 5] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega),hagree 5 (by omega)]
  have hmem : wordPrefix q 6 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) := by
    rw [← hprefix]
    exact actual_mem_prefixPredecessors q W 6 ha (by decide) hW6
  exact ⟨hW6,hmem,hw⟩

/-- Every checked rank bounds the age of this same positive ordinary-orbit row. -/
theorem numeric_time_le_rank (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 6 ≤ L →
      lookup rankTree (wordPrefix (columnSum d L) 6) = some r →
      t ≤ r := by
  induction t with
  | zero =>
      intro _d _L r _hd _hL _hr
      exact Nat.zero_le r
  | succ t ih =>
      intro d L r hd hL hr
      have haTarget : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit n (t+1)) d L hd
      have hL7 := nonpal_width_seven (columnSum d L) L haTarget hL
        (lookup_all checked_widths hr).2
      obtain ⟨e,W,he⟩ := canonical_exists (orbit n t) (orbit_positive n hn t)
      have hdStep : Canonical (step (orbit n t)) d L := hd
      obtain ⟨hW,hmem,_hw⟩ := canonical_predecessor_six
        (orbit n t) e d W L he hdStep hL7
      obtain ⟨s,hs,hslt⟩ := checkedRows_closed checked_rows hr hmem
      have htime := ih e W s he hW hs
      omega

private theorem lifted_case_spec
    (p q r s z : Word) (allowed : List Word)
    (hp : (p,q,r,s,z,allowed) ∈ liftedCases) :
    (p,q) ∈ liftedRows ∧ (q,r) ∈ liftedRows ∧
    (r,s) ∈ liftedRows ∧ (s,z) ∈ liftedRows ∧
    (z,allowed) ∈ forkCases ∧ p.take 5 = [18,16,13,5,15] ∧
    p[0]! ≠ p[5]! := by
  have checked : liftedCases.all (fun item => decide
      ((item.1,item.2.1) ∈ liftedRows ∧
       (item.2.1,item.2.2.1) ∈ liftedRows ∧
       (item.2.2.1,item.2.2.2.1) ∈ liftedRows ∧
       (item.2.2.2.1,item.2.2.2.2.1) ∈ liftedRows ∧
       (item.2.2.2.2.1,item.2.2.2.2.2) ∈ forkCases ∧
       item.1.take 5 = [18,16,13,5,15] ∧ item.1[0]! ≠ item.1[5]!)) = true := by
    decide
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked) (p,q,r,s,z,allowed) hp)

private theorem numeric_lifted_predecessor
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 7 ≤ L)
    (p s : Word) (hp : (p,s) ∈ liftedRows)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    wordPrefix (columnSum e W) 6 = s := by
  have hrow : SevenColumn.prefixPredecessors p = [s] :=
    (of_decide_eq_true ((List.all_eq_true.mp checked_lifted_rows) (p,s) hp)).1
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  obtain ⟨_hW,hmem,_hw⟩ := canonical_predecessor_six
    (orbit n (t-1)) e d W L he hdStep hL
  rw [hcurrent,hrow] at hmem
  simpa only [List.mem_singleton] using hmem

private theorem numeric_fork_after_eight
    (n t : Nat) (hn : 0 < n) (ht : 8 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 7 ≤ L)
    (p : Word) (allowed : List Word) (hp : (p,allowed) ∈ forkCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 6 ∈ allowed ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
  have checked := (List.all_eq_true.mp checked_fork_rows) (p,allowed) hp
  rcases Bool.and_eq_true_iff.mp checked with ⟨hrows,hshape⟩
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  obtain ⟨hW,hmem,hw⟩ := canonical_predecessor_six
    (orbit n (t-1)) e d W L he hdStep hL
  rw [hcurrent] at hmem
  have hallowed : wordPrefix (columnSum e W) 6 ∈ allowed := by
    by_cases hy : wordPrefix (columnSum e W) 6 ∈ allowed
    · exact hy
    · have hcheck := (List.all_eq_true.mp hrows) (wordPrefix (columnSum e W) 6) hmem
      have hbelow : checkBelow rankTree 7 (wordPrefix (columnSum e W) 6) = true := by
        simpa [hy] using hcheck
      obtain ⟨r,hr,hr7⟩ := checkBelow_sound hbelow
      have htime := numeric_time_le_rank n hn (t-1) e W r he hW hr
      omega
  have hspec := of_decide_eq_true
    ((List.all_eq_true.mp hshape) (wordPrefix (columnSum e W) 6) hallowed)
  have houter : columnSum e W 0 = 10 := hspec.2
  have ha : Admissible W (columnSum e W) :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hg := OverflowNormalizationNine.outer_large_overflow (columnSum e W) W ha (by omega)
  have hLW : L = W+1 := by simpa [nextWidth,hg] using hw.symm
  exact ⟨hW,hallowed,hg,hLW⟩

def LiftedHistory (f a b c e : Nat → Nat) (V A B C E L : Nat)
    (q r s z : Word) (allowed : List Word) : Prop :=
  OlderFiveForcedHistory.FourHistory a b c e A B C E L ∧
  6 ≤ V ∧ wordPrefix (columnSum f V) 6 ∈ allowed ∧
  wordPrefix (columnSum a A) 6 = z ∧ wordPrefix (columnSum b B) 6 = s ∧
  wordPrefix (columnSum c C) 6 = r ∧ wordPrefix (columnSum e E) 6 = q ∧
  carry (columnSum f V) V = 1 ∧ A = V+1

/-- The five older rows are the supplied canonical rows of this same orbit. -/
theorem numeric_after_twelve_history
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (f a b c e d : Nat → Nat) (V A B C E L : Nat)
    (hf : Canonical (orbit n (t-5)) f V)
    (ha : Canonical (orbit n (t-4)) a A)
    (hb : Canonical (orbit n (t-3)) b B)
    (hc : Canonical (orbit n (t-2)) c C)
    (he : Canonical (orbit n (t-1)) e E)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p q r s z : Word) (allowed : List Word)
    (hp : (p,q,r,s,z,allowed) ∈ liftedCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    LiftedHistory f a b c e V A B C E L q r s z allowed := by
  obtain ⟨hpq,hqr,hrs,hsz,hfork,hp5,hne⟩ := lifted_case_spec p q r s z allowed hp
  have hL7 : 7 ≤ L := by
    by_cases hwide : 7 ≤ L
    · exact hwide
    · have hsix : L = 6 := by omega
      have haTarget : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit n t) d L hd
      have hsym := haTarget.2.2.2.1 0 (by omega)
      have h05 : columnSum d L 0 = columnSum d L 5 := by
        simpa only [hsix] using hsym
      have h0 := congrArg (fun w : Word => w[0]!) hcurrent
      have h5 := congrArg (fun w : Word => w[5]!) hcurrent
      change columnSum d L 0 = p[0]! at h0
      change columnSum d L 5 = p[5]! at h5
      exact False.elim (hne (h0.symm.trans (h05.trans h5)))
  have hbase : wordPrefix (columnSum d L) 5 = [18,16,13,5,15] := by
    have h := congrArg (fun w : Word => w.take 5) hcurrent
    change wordPrefix (columnSum d L) 5 = p.take 5 at h
    exact h.trans hp5
  have hfour := OlderFiveForcedHistory.numeric_four_nongrowth
    n t (by omega) a b c e d A B C E L ha hb hc he hd hL hbase
  have hkeep := hfour
  obtain ⟨_hA,_hB,_hC,_hE,_hap5,_hbp5,_hcp5,_hep5,
    hAL,hBL,hCL,hEL,_hca,_hcb,_hcc,_hce⟩ := hfour
  have hep := numeric_lifted_predecessor
    n t (by omega) e d E L he hd hL7 p q hpq hcurrent
  have hct : Canonical (orbit n ((t-1)-1)) c C := by
    simpa only [show (t-1)-1 = t-2 by omega] using hc
  have hcp := numeric_lifted_predecessor
    n (t-1) (by omega) c e C E hct he (by omega) q r hqr hep
  have hbt : Canonical (orbit n ((t-2)-1)) b B := by
    simpa only [show (t-2)-1 = t-3 by omega] using hb
  have hbp := numeric_lifted_predecessor
    n (t-2) (by omega) b c B C hbt hc (by omega) r s hrs hcp
  have hat : Canonical (orbit n ((t-3)-1)) a A := by
    simpa only [show (t-3)-1 = t-4 by omega] using ha
  have hap := numeric_lifted_predecessor
    n (t-3) (by omega) a b A B hat hb (by omega) s z hsz hbp
  have hft : Canonical (orbit n ((t-4)-1)) f V := by
    simpa only [show (t-4)-1 = t-5 by omega] using hf
  obtain ⟨hV,hfp,hcf,hAV⟩ := numeric_fork_after_eight
    n (t-4) hn (by omega) f a V A hft ha (by omega) z allowed hfork hap
  exact ⟨hkeep,hV,hfp,hap,hbp,hcp,hep,hcf,hAV⟩

theorem numeric_after_twelve_history_exists
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L)
    (p q r s z : Word) (allowed : List Word)
    (hp : (p,q,r,s,z,allowed) ∈ liftedCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    ∃ (f a b c e : Nat → Nat) (V A B C E : Nat),
      Canonical (orbit n (t-5)) f V ∧ Canonical (orbit n (t-4)) a A ∧
      Canonical (orbit n (t-3)) b B ∧ Canonical (orbit n (t-2)) c C ∧
      Canonical (orbit n (t-1)) e E ∧
      LiftedHistory f a b c e V A B C E L q r s z allowed := by
  obtain ⟨f,V,hf⟩ := canonical_exists (orbit n (t-5)) (orbit_positive n hn (t-5))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit n (t-4)) (orbit_positive n hn (t-4))
  obtain ⟨b,B,hb⟩ := canonical_exists (orbit n (t-3)) (orbit_positive n hn (t-3))
  obtain ⟨c,C,hc⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  exact ⟨f,a,b,c,e,V,A,B,C,E,hf,ha,hb,hc,he,
    numeric_after_twelve_history n t hn ht f a b c e d V A B C E L
      hf ha hb hc he hd hL p q r s z allowed hp hcurrent⟩

#print axioms checked_rows
#print axioms checked_lifted_rows
#print axioms checked_fork_rows
#print axioms numeric_time_le_rank
#print axioms numeric_after_twelve_history
#print axioms numeric_after_twelve_history_exists
end P196.Direct196Nongrowth.OldestSixLiftedFork
