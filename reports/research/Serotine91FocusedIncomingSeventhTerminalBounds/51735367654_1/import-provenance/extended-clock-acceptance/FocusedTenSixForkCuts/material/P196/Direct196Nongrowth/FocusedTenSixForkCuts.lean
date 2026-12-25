import P196.Direct196Nongrowth.EarlierSixAncestryCuts
import P196.Direct196Nongrowth.OldestSixLiftedFork

/-! Sixth-column refinement for the two focused fourth10 cases.
418 new inverse rows borrow existing EarlierSix, EarlierFive and OldestSix ranks.
The data comes from saved complete rows. No realization is asserted. -/
namespace P196.Direct196Nongrowth.FocusedTenSixForkCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def newRankTree : RankTree :=
  (RankTree.node 59617748 [5,1,8,17,2,4] 1
  (RankTree.node 53381492 [2,10,11,13,3,4] 4
  (RankTree.node 51270464 [1,13,7,17,8,9] 0
  (RankTree.node 50361116 [1,6,8,6,9,1] 0
  (RankTree.node 50213845 [1,5,5,16,9,18] 0
  (RankTree.node 50047695 [1,4,0,12,5,4] 0
  (RankTree.node 50047286 [1,4,0,11,2,13] 0
  (RankTree.node 49912180 [1,2,18,16,16,16] 0
  (RankTree.node 49912179 [1,2,18,16,16,15] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50047285 [1,4,0,11,2,12] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 50047694 [1,4,0,12,5,3] 0
  (RankTree.node 50047693 [1,4,0,12,5,2] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 50213457 [1,5,5,15,8,10] 0
  (RankTree.node 50047715 [1,4,0,12,6,5] 0
  (RankTree.node 50047714 [1,4,0,12,6,4] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50047716 [1,4,0,12,6,6] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 50213844 [1,5,5,16,9,17] 0
  (RankTree.node 50213458 [1,5,5,15,8,11] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 50221226 [1,5,6,17,18,8] 0
  (RankTree.node 50221204 [1,5,6,17,17,5] 0
  (RankTree.node 50213866 [1,5,5,16,11,1] 0
  (RankTree.node 50213865 [1,5,5,16,11,0] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50221203 [1,5,6,17,17,4] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 50221225 [1,5,6,17,18,7] 0
  (RankTree.node 50221205 [1,5,6,17,17,6] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 50361094 [1,6,8,6,7,17] 0
  (RankTree.node 50221232 [1,5,6,17,18,14] 0
  (RankTree.node 50221229 [1,5,6,17,18,11] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 50361115 [1,6,8,6,9,0] 0
  (RankTree.node 50361095 [1,6,8,6,7,18] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 50769696 [1,9,10,17,5,5] 0
  (RankTree.node 50368864 [1,6,9,8,17,16] 0
  (RankTree.node 50368476 [1,6,9,7,16,8] 0
  (RankTree.node 50368455 [1,6,9,7,15,6] 0
  (RankTree.node 50368454 [1,6,9,7,15,5] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50368475 [1,6,9,7,16,7] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 50368863 [1,6,9,8,17,15] 0
  (RankTree.node 50368862 [1,6,9,8,17,14] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 50633405 [1,8,10,0,14,1] 0
  (RankTree.node 50368885 [1,6,9,8,18,18] 0
  (RankTree.node 50368884 [1,6,9,8,18,17] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 50769694 [1,9,10,17,5,3] 0
  (RankTree.node 50769693 [1,9,10,17,5,2] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 50770102 [1,9,10,18,7,12] 0
  (RankTree.node 50769720 [1,9,10,17,6,10] 0
  (RankTree.node 50769716 [1,9,10,17,6,6] 0
  (RankTree.node 50769714 [1,9,10,17,6,4] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 50769719 [1,9,10,17,6,9] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 50769724 [1,9,10,17,6,14] 0
  (RankTree.node 50769722 [1,9,10,17,6,12] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 50770123 [1,9,10,18,8,14] 0
  (RankTree.node 50770118 [1,9,10,18,8,9] 0
  (RankTree.node 50770103 [1,9,10,18,7,13] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 50777529 [1,9,12,0,18,10] 0
  (RankTree.node 50770124 [1,9,10,18,8,15] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 51425875 [1,14,11,10,18,0] 0
  (RankTree.node 51417724 [1,14,10,7,7,0] 0
  (RankTree.node 51417698 [1,14,10,7,5,12] 0
  (RankTree.node 51270857 [1,13,7,18,10,3] 0
  (RankTree.node 51270470 [1,13,7,17,8,15] 0
  (RankTree.node 51270469 [1,13,7,17,8,14] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 51270856 [1,13,7,18,10,2] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 51270878 [1,13,7,18,11,5] 0
  (RankTree.node 51270877 [1,13,7,18,11,4] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 51417714 [1,14,10,7,6,9] 0
  (RankTree.node 51417701 [1,14,10,7,5,15] 0
  (RankTree.node 51417699 [1,14,10,7,5,13] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 51417721 [1,14,10,7,6,16] 0
  (RankTree.node 51417719 [1,14,10,7,6,14] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 51425467 [1,14,11,9,15,10] 0
  (RankTree.node 51418107 [1,14,10,8,8,3] 0
  (RankTree.node 51417728 [1,14,10,7,7,4] 0
  (RankTree.node 51417726 [1,14,10,7,7,2] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 51418106 [1,14,10,8,8,2] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 51418128 [1,14,10,8,9,5] 0
  (RankTree.node 51418127 [1,14,10,8,9,4] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 51425471 [1,14,11,9,15,14] 0
  (RankTree.node 51425469 [1,14,11,9,15,12] 0
  (RankTree.node 51425468 [1,14,11,9,15,11] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 51425489 [1,14,11,9,16,13] 0
  (RankTree.node 51425487 [1,14,11,9,16,11] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 53049206 [2,8,1,4,13,9] 1
  (RankTree.node 53048349 [2,8,1,2,6,7] 1
  (RankTree.node 52771639 [2,5,17,14,15,13] 1
  (RankTree.node 52771621 [2,5,17,14,14,14] 1
  (RankTree.node 52771618 [2,5,17,14,14,11] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 52771638 [2,5,17,14,15,12] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53048347 [2,8,1,2,6,5] 1
  (RankTree.node 52771640 [2,5,17,14,15,14] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 53049165 [2,8,1,4,11,6] 1
  (RankTree.node 53049164 [2,8,1,4,11,5] 1
  (RankTree.node 53049163 [2,8,1,4,11,4] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 53049168 [2,8,1,4,11,9] 1
  (RankTree.node 53049166 [2,8,1,4,11,7] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 53381447 [2,10,11,13,0,16] 1
  (RankTree.node 53380691 [2,10,11,10,18,1] 1
  (RankTree.node 53049209 [2,8,1,4,13,12] 1
  (RankTree.node 53049207 [2,8,1,4,13,10] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53380690 [2,10,11,10,18,0] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53380696 [2,10,11,10,18,6] 1
  (RankTree.node 53380693 [2,10,11,10,18,3] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 53381489 [2,10,11,13,3,1] 1
  (RankTree.node 53381449 [2,10,11,13,0,18] 1
  (RankTree.node 53381448 [2,10,11,13,0,17] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 53381491 [2,10,11,13,3,3] 4
  (RankTree.node 53381490 [2,10,11,13,3,2] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))))
  (RankTree.node 55659611 [3,9,1,15,14,4] 1
  (RankTree.node 53691052 [2,12,18,15,12,16] 1
  (RankTree.node 53397008 [2,10,13,18,2,16] 0
  (RankTree.node 53396214 [2,10,13,15,18,1] 1
  (RankTree.node 53396209 [2,10,13,15,17,15] 1
  (RankTree.node 53396167 [2,10,13,15,15,11] 1
  (RankTree.node 53396166 [2,10,13,15,15,10] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53396169 [2,10,13,15,15,13] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53396212 [2,10,13,15,17,18] 1
  (RankTree.node 53396210 [2,10,13,15,17,16] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 53396966 [2,10,13,18,0,12] 0
  (RankTree.node 53396222 [2,10,13,15,18,9] 1
  (RankTree.node 53396217 [2,10,13,15,18,4] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53396965 [2,10,13,18,0,11] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53396968 [2,10,13,18,0,14] 0
  (RankTree.node 53396967 [2,10,13,18,0,13] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 53676349 [2,12,16,12,18,0] 1
  (RankTree.node 53676307 [2,12,16,12,15,15] 1
  (RankTree.node 53397010 [2,10,13,18,2,18] 0
  (RankTree.node 53397009 [2,10,13,18,2,17] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53397013 [2,10,13,18,3,2] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53676310 [2,12,16,12,15,18] 0
  (RankTree.node 53676308 [2,12,16,12,15,16] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 53676355 [2,12,16,12,18,6] 1
  (RankTree.node 53676352 [2,12,16,12,18,3] 1
  (RankTree.node 53676350 [2,12,16,12,18,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 53691011 [2,12,18,15,10,13] 1
  (RankTree.node 53691009 [2,12,18,15,10,11] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 55371253 [3,6,16,14,18,9] 1
  (RankTree.node 53691869 [2,12,18,17,17,16] 1
  (RankTree.node 53691826 [2,12,18,17,15,11] 1
  (RankTree.node 53691056 [2,12,18,15,13,1] 1
  (RankTree.node 53691054 [2,12,18,15,12,18] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 53691825 [2,12,18,17,15,10] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 53691868 [2,12,18,17,17,15] 1
  (RankTree.node 53691828 [2,12,18,17,15,13] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 53691876 [2,12,18,17,18,4] 0
  (RankTree.node 53691873 [2,12,18,17,18,1] 0
  (RankTree.node 53691871 [2,12,18,17,17,18] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 54214414 [2,17,0,2,8,4] 1
  (RankTree.node 53691881 [2,12,18,17,18,9] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 55659557 [3,9,1,15,11,7] 1
  (RankTree.node 55372052 [3,6,16,17,3,10] 1
  (RankTree.node 55372009 [3,6,16,17,1,5] 1
  (RankTree.node 55371255 [3,6,16,14,18,11] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 55372011 [3,6,16,17,1,7] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 55659554 [3,9,1,15,11,4] 1
  (RankTree.node 55372054 [3,6,16,17,3,12] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 55659600 [3,9,1,15,13,12] 1
  (RankTree.node 55659597 [3,9,1,15,13,9] 1
  (RankTree.node 55659561 [3,9,1,15,11,11] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 55659610 [3,9,1,15,14,3] 1
  (RankTree.node 55659608 [3,9,1,15,14,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 59052518 [4,16,2,9,7,5] 2
  (RankTree.node 58490497 [4,11,15,10,10,4] 2
  (RankTree.node 55674735 [3,9,4,0,12,4] 1
  (RankTree.node 55660414 [3,9,1,17,18,9] 1
  (RankTree.node 55660371 [3,9,1,17,16,4] 1
  (RankTree.node 55659616 [3,9,1,15,14,9] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 55660373 [3,9,1,17,16,6] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 55674733 [3,9,4,0,12,2] 1
  (RankTree.node 55660416 [3,9,1,17,18,11] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 55674773 [3,9,4,0,14,4] 1
  (RankTree.node 55674740 [3,9,4,0,12,9] 1
  (RankTree.node 55674737 [3,9,4,0,12,6] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 55675549 [3,9,4,2,17,1] 1
  (RankTree.node 55674776 [3,9,4,0,14,7] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 59052429 [4,16,2,9,2,11] 2
  (RankTree.node 59050818 [4,16,2,4,12,15] 2
  (RankTree.node 59050814 [4,16,2,4,12,11] 2
  (RankTree.node 59050813 [4,16,2,4,12,10] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59050817 [4,16,2,4,12,14] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59052428 [4,16,2,9,2,10] 2
  (RankTree.node 59052427 [4,16,2,9,2,9] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 59052434 [4,16,2,9,2,16] 2
  (RankTree.node 59052433 [4,16,2,9,2,15] 2
  (RankTree.node 59052432 [4,16,2,9,2,14] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 59052514 [4,16,2,9,7,1] 2
  (RankTree.node 59052513 [4,16,2,9,7,0] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 59586800 [5,1,4,7,7,7] 5
  (RankTree.node 59586711 [5,1,4,7,2,13] 2
  (RankTree.node 59585185 [5,1,4,2,17,7] 2
  (RankTree.node 59585180 [5,1,4,2,17,2] 2
  (RankTree.node 59052519 [4,16,2,9,7,6] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59585181 [5,1,4,2,17,3] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59585192 [5,1,4,2,17,14] 2
  (RankTree.node 59585186 [5,1,4,2,17,8] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 59586716 [5,1,4,7,2,18] 0
  (RankTree.node 59586715 [5,1,4,7,2,17] 2
  (RankTree.node 59586712 [5,1,4,7,2,14] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 59586797 [5,1,4,7,7,4] 2
  (RankTree.node 59586796 [5,1,4,7,7,3] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 59616218 [5,1,8,12,16,13] 2
  (RankTree.node 59616136 [5,1,8,12,12,7] 2
  (RankTree.node 59616131 [5,1,8,12,12,2] 2
  (RankTree.node 59586801 [5,1,4,7,7,8] 5
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59616132 [5,1,8,12,12,3] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59616217 [5,1,8,12,16,12] 2
  (RankTree.node 59616137 [5,1,8,12,12,8] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 59616228 [5,1,8,12,17,4] 2
  (RankTree.node 59616223 [5,1,8,12,16,18] 2
  (RankTree.node 59616222 [5,1,8,12,16,17] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 59617747 [5,1,8,17,2,3] 1
  (RankTree.node 59616233 [5,1,8,12,17,9] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))))
  (RankTree.node 70997417 [9,12,14,18,14,3] 0
  (RankTree.node 63720394 [6,13,18,0,14,18] 0
  (RankTree.node 60207450 [5,5,18,16,12,3] 2
  (RankTree.node 60176503 [5,5,14,6,17,7] 2
  (RankTree.node 59617843 [5,1,8,17,7,4] 1
  (RankTree.node 59617834 [5,1,8,17,6,14] 1
  (RankTree.node 59617752 [5,1,8,17,2,8] 1
  (RankTree.node 59617751 [5,1,8,17,2,7] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 59617833 [5,1,8,17,6,13] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 59617838 [5,1,8,17,6,18] 0
  (RankTree.node 59617837 [5,1,8,17,6,17] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 60176419 [5,5,14,6,12,18] 1
  (RankTree.node 60176414 [5,5,14,6,12,13] 2
  (RankTree.node 60176413 [5,5,14,6,12,12] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 60176418 [5,5,14,6,12,17] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 60176499 [5,5,14,6,17,3] 2
  (RankTree.node 60176498 [5,5,14,6,17,2] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 60205902 [5,5,18,12,6,13] 2
  (RankTree.node 60205817 [5,5,18,12,2,4] 2
  (RankTree.node 60176510 [5,5,14,6,17,14] 2
  (RankTree.node 60176504 [5,5,14,6,17,8] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 60205816 [5,5,18,12,2,3] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 60205821 [5,5,18,12,2,8] 2
  (RankTree.node 60205820 [5,5,18,12,2,7] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 60205907 [5,5,18,12,6,18] 2
  (RankTree.node 60205906 [5,5,18,12,6,17] 2
  (RankTree.node 60205903 [5,5,18,12,6,14] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 60207449 [5,5,18,16,12,2] 2
  (RankTree.node 60205912 [5,5,18,12,7,4] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 63689767 [6,13,13,10,18,0] 2
  (RankTree.node 60207546 [5,5,18,16,17,4] 1
  (RankTree.node 60207536 [5,5,18,16,16,13] 2
  (RankTree.node 60207455 [5,5,18,16,12,8] 2
  (RankTree.node 60207454 [5,5,18,16,12,7] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 60207535 [5,5,18,16,16,12] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 60207541 [5,5,18,16,16,18] 2
  (RankTree.node 60207540 [5,5,18,16,16,17] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 61849170 [5,18,11,4,6,9] 0
  (RankTree.node 61259486 [5,14,1,4,16,9] 2
  (RankTree.node 60207551 [5,5,18,16,17,9] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 61850970 [5,18,11,9,6,4] 0
  (RankTree.node 61849175 [5,18,11,4,6,14] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 63720295 [6,13,18,0,9,14] 0
  (RankTree.node 63691382 [6,13,13,15,8,0] 2
  (RankTree.node 63691297 [6,13,13,15,3,10] 2
  (RankTree.node 63689771 [6,13,13,10,18,4] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 63691302 [6,13,13,15,3,15] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 63720290 [6,13,18,0,9,9] 0
  (RankTree.node 63691387 [6,13,13,15,8,5] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 63720380 [6,13,18,0,14,4] 0
  (RankTree.node 63720376 [6,13,18,0,14,0] 0
  (RankTree.node 63720299 [6,13,18,0,9,18] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 63720393 [6,13,18,0,14,17] 0
  (RankTree.node 63720390 [6,13,18,0,14,14] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 64303648 [6,18,8,1,8,10] 2
  (RankTree.node 64272976 [6,18,3,11,9,4] 2
  (RankTree.node 64272868 [6,18,3,11,3,10] 2
  (RankTree.node 63721996 [6,13,18,5,4,5] 0
  (RankTree.node 63720466 [6,13,18,0,18,14] 0
  (RankTree.node 63720462 [6,13,18,0,18,10] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 63721991 [6,13,18,5,4,0] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 63722082 [6,13,18,5,8,15] 0
  (RankTree.node 63722077 [6,13,18,5,8,10] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 64272885 [6,18,3,11,4,8] 2
  (RankTree.node 64272881 [6,18,3,11,4,4] 2
  (RankTree.node 64272873 [6,18,3,11,3,15] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 64272958 [6,18,3,11,8,5] 2
  (RankTree.node 64272953 [6,18,3,11,8,0] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 64274591 [6,18,3,15,18,4] 2
  (RankTree.node 64274502 [6,18,3,15,13,10] 2
  (RankTree.node 64272980 [6,18,3,11,9,8] 2
  (RankTree.node 64272979 [6,18,3,11,9,7] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 64272981 [6,18,3,11,9,9] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 64274587 [6,18,3,15,18,0] 2
  (RankTree.node 64274506 [6,18,3,15,13,14] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 64303571 [6,18,8,1,4,9] 2
  (RankTree.node 64303567 [6,18,8,1,4,5] 2
  (RankTree.node 64303562 [6,18,8,1,4,0] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 64303580 [6,18,8,1,4,18] 2
  (RankTree.node 64303576 [6,18,8,1,4,14] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 70935521 [9,12,5,18,5,9] 3
  (RankTree.node 70932266 [9,12,5,9,5,3] 3
  (RankTree.node 64305282 [6,18,8,5,18,10] 0
  (RankTree.node 64305196 [6,18,8,5,14,0] 0
  (RankTree.node 64303653 [6,18,8,1,8,15] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 64305200 [6,18,8,5,14,4] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 70932264 [9,12,5,9,5,1] 3
  (RankTree.node 64305286 [6,18,8,5,18,14] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 70932275 [9,12,5,9,5,12] 3
  (RankTree.node 70932273 [9,12,5,9,5,10] 3
  (RankTree.node 70932272 [9,12,5,9,5,9] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 70935515 [9,12,5,18,5,3] 3
  (RankTree.node 70935513 [9,12,5,18,5,1] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 70997244 [9,12,14,18,5,1] 0
  (RankTree.node 70935686 [9,12,5,18,14,3] 3
  (RankTree.node 70935524 [9,12,5,18,5,12] 3
  (RankTree.node 70935522 [9,12,5,18,5,10] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 70935684 [9,12,5,18,14,1] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 70935695 [9,12,5,18,14,12] 3
  (RankTree.node 70935693 [9,12,5,18,14,10] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 70997253 [9,12,14,18,5,10] 0
  (RankTree.node 70997252 [9,12,14,18,5,9] 0
  (RankTree.node 70997246 [9,12,14,18,5,3] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 70997415 [9,12,14,18,14,1] 0
  (RankTree.node 70997255 [9,12,14,18,5,12] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))))
  (RankTree.node 73362160 [10,11,17,14,5,6] 3
  (RankTree.node 72189273 [10,2,17,14,5,8] 2
  (RankTree.node 72127713 [10,2,8,14,14,8] 4
  (RankTree.node 72124484 [10,2,8,5,15,9] 3
  (RankTree.node 72124464 [10,2,8,5,14,8] 3
  (RankTree.node 70997426 [9,12,14,18,14,12] 0
  (RankTree.node 70997424 [9,12,14,18,14,10] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72124462 [10,2,8,5,14,6] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 72124473 [10,2,8,5,14,17] 3
  (RankTree.node 72124471 [10,2,8,5,14,15] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 72127549 [10,2,8,14,5,15] 3
  (RankTree.node 72127542 [10,2,8,14,5,8] 3
  (RankTree.node 72127540 [10,2,8,14,5,6] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 72127711 [10,2,8,14,14,6] 4
  (RankTree.node 72127551 [10,2,8,14,5,17] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 72186193 [10,2,17,5,14,6] 3
  (RankTree.node 72186024 [10,2,17,5,5,8] 3
  (RankTree.node 72127722 [10,2,8,14,14,17] 6
  (RankTree.node 72127720 [10,2,8,14,14,15] 6
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72186022 [10,2,17,5,5,6] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 72186033 [10,2,17,5,5,17] 3
  (RankTree.node 72186031 [10,2,17,5,5,15] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 72186204 [10,2,17,5,14,17] 3
  (RankTree.node 72186202 [10,2,17,5,14,15] 3
  (RankTree.node 72186195 [10,2,17,5,14,8] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 72189271 [10,2,17,14,5,6] 2
  (RankTree.node 72186215 [10,2,17,5,15,9] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 73300602 [10,11,8,14,14,8] 3
  (RankTree.node 72189464 [10,2,17,14,15,9] 2
  (RankTree.node 72189444 [10,2,17,14,14,8] 2
  (RankTree.node 72189282 [10,2,17,14,5,17] 2
  (RankTree.node 72189280 [10,2,17,14,5,15] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 72189442 [10,2,17,14,14,6] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 72189453 [10,2,17,14,14,17] 1
  (RankTree.node 72189451 [10,2,17,14,14,15] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 73300438 [10,11,8,14,5,15] 2
  (RankTree.node 73300431 [10,11,8,14,5,8] 3
  (RankTree.node 73300429 [10,11,8,14,5,6] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 73300600 [10,11,8,14,14,6] 3
  (RankTree.node 73300440 [10,11,8,14,5,17] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 73358922 [10,11,17,5,5,17] 3
  (RankTree.node 73358911 [10,11,17,5,5,6] 3
  (RankTree.node 73300611 [10,11,8,14,14,17] 3
  (RankTree.node 73300609 [10,11,8,14,14,15] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 73300622 [10,11,8,14,15,9] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 73358920 [10,11,17,5,5,15] 3
  (RankTree.node 73358913 [10,11,17,5,5,8] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 73359091 [10,11,17,5,14,15] 3
  (RankTree.node 73359084 [10,11,17,5,14,8] 3
  (RankTree.node 73359082 [10,11,17,5,14,6] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 73359104 [10,11,17,5,15,9] 3
  (RankTree.node 73359093 [10,11,17,5,14,17] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 80268142 [13,7,17,11,8,1] 1
  (RankTree.node 80203333 [13,7,8,2,17,1] 3
  (RankTree.node 73362342 [10,11,17,14,14,17] 3
  (RankTree.node 73362331 [10,11,17,14,14,6] 3
  (RankTree.node 73362169 [10,11,17,14,5,15] 3
  (RankTree.node 73362162 [10,11,17,14,5,8] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 73362171 [10,11,17,14,5,17] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 73362340 [10,11,17,14,14,15] 3
  (RankTree.node 73362333 [10,11,17,14,14,8] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 75349620 [11,8,3,9,13,9] 3
  (RankTree.node 75349611 [11,8,3,9,13,0] 3
  (RankTree.node 73362353 [10,11,17,14,15,9] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 76522509 [11,17,3,9,13,9] 1
  (RankTree.node 76522500 [11,17,3,9,13,0] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 80264902 [13,7,17,2,8,10] 1
  (RankTree.node 80206582 [13,7,8,11,17,1] 3
  (RankTree.node 80206411 [13,7,8,11,8,1] 3
  (RankTree.node 80203342 [13,7,8,2,17,10] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 80206420 [13,7,8,11,8,10] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 80264893 [13,7,17,2,8,1] 1
  (RankTree.node 80206591 [13,7,8,11,17,10] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 80264928 [13,7,17,2,9,17] 1
  (RankTree.node 80264927 [13,7,17,2,9,16] 1
  (RankTree.node 80264920 [13,7,17,2,9,9] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 80265073 [13,7,17,2,17,10] 1
  (RankTree.node 80265064 [13,7,17,2,17,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 81379471 [13,16,8,11,17,1] 3
  (RankTree.node 81376085 [13,16,8,2,9,16] 3
  (RankTree.node 81376051 [13,16,8,2,8,1] 3
  (RankTree.node 80268313 [13,7,17,11,17,1] 1
  (RankTree.node 80268151 [13,7,17,11,8,10] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 80268322 [13,7,17,11,17,10] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 81376078 [13,16,8,2,9,9] 3
  (RankTree.node 81376060 [13,16,8,2,8,10] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 81376231 [13,16,8,2,17,10] 3
  (RankTree.node 81376222 [13,16,8,2,17,1] 3
  (RankTree.node 81376086 [13,16,8,2,9,17] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 81379309 [13,16,8,11,8,10] 3
  (RankTree.node 81379300 [13,16,8,11,8,1] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 81437953 [13,16,17,2,17,1] 3
  (RankTree.node 81437809 [13,16,17,2,9,9] 3
  (RankTree.node 81437782 [13,16,17,2,8,1] 1
  (RankTree.node 81379480 [13,16,8,11,17,10] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 81437791 [13,16,17,2,8,10] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 81437817 [13,16,17,2,9,17] 3
  (RankTree.node 81437816 [13,16,17,2,9,16] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 81441040 [13,16,17,11,8,10] 3
  (RankTree.node 81441031 [13,16,17,11,8,1] 1
  (RankTree.node 81437962 [13,16,17,2,17,10] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 81441211 [13,16,17,11,17,10] 1
  (RankTree.node 81441202 [13,16,17,11,17,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))))))

def mixedLookup (w : Word) : Option Nat :=
  match EarlierSixAncestryCuts.mixedLookup w with
  | some r => some r
  | none =>
      match lookup OldestSixLiftedFork.rankTree w with
      | some r => some r
      | none => lookup newRankTree w

def mixedBelow (r : Nat) (w : Word) : Bool :=
  match mixedLookup w with
  | none => false
  | some s => decide (s < r)

def checkNewRow (p : Word) (r : Nat) : Bool :=
  (SevenColumn.prefixPredecessors p).all (mixedBelow r)

private theorem row_000 :
    checkNewRow [1,2,18,16,16,15] 0 = true := by
  decide

private theorem row_001 :
    checkNewRow [1,2,18,16,16,16] 0 = true := by
  decide

private theorem row_002 :
    checkNewRow [1,4,0,11,2,12] 0 = true := by
  decide

private theorem row_003 :
    checkNewRow [1,4,0,11,2,13] 0 = true := by
  decide

private theorem row_004 :
    checkNewRow [1,4,0,12,5,2] 0 = true := by
  decide

private theorem row_005 :
    checkNewRow [1,4,0,12,5,3] 0 = true := by
  decide

private theorem row_006 :
    checkNewRow [1,4,0,12,5,4] 0 = true := by
  decide

private theorem row_007 :
    checkNewRow [1,4,0,12,6,4] 0 = true := by
  decide

private theorem row_008 :
    checkNewRow [1,4,0,12,6,5] 0 = true := by
  decide

private theorem row_009 :
    checkNewRow [1,4,0,12,6,6] 0 = true := by
  decide

private theorem row_010 :
    checkNewRow [1,5,5,15,8,10] 0 = true := by
  decide

private theorem row_011 :
    checkNewRow [1,5,5,15,8,11] 0 = true := by
  decide

private theorem row_012 :
    checkNewRow [1,5,5,16,9,17] 0 = true := by
  decide

private theorem row_013 :
    checkNewRow [1,5,5,16,9,18] 0 = true := by
  decide

private theorem row_014 :
    checkNewRow [1,5,5,16,11,0] 0 = true := by
  decide

private theorem row_015 :
    checkNewRow [1,5,5,16,11,1] 0 = true := by
  decide

private theorem row_016 :
    checkNewRow [1,5,6,17,17,4] 0 = true := by
  decide

private theorem row_017 :
    checkNewRow [1,5,6,17,17,5] 0 = true := by
  decide

private theorem row_018 :
    checkNewRow [1,5,6,17,17,6] 0 = true := by
  decide

private theorem row_019 :
    checkNewRow [1,5,6,17,18,7] 0 = true := by
  decide

private theorem row_020 :
    checkNewRow [1,5,6,17,18,8] 0 = true := by
  decide

private theorem row_021 :
    checkNewRow [1,5,6,17,18,11] 0 = true := by
  decide

private theorem row_022 :
    checkNewRow [1,5,6,17,18,14] 0 = true := by
  decide

private theorem row_023 :
    checkNewRow [1,6,8,6,7,17] 0 = true := by
  decide

private theorem row_024 :
    checkNewRow [1,6,8,6,7,18] 0 = true := by
  decide

private theorem row_025 :
    checkNewRow [1,6,8,6,9,0] 0 = true := by
  decide

private theorem row_026 :
    checkNewRow [1,6,8,6,9,1] 0 = true := by
  decide

private theorem row_027 :
    checkNewRow [1,6,9,7,15,5] 0 = true := by
  decide

private theorem row_028 :
    checkNewRow [1,6,9,7,15,6] 0 = true := by
  decide

private theorem row_029 :
    checkNewRow [1,6,9,7,16,7] 0 = true := by
  decide

private theorem row_030 :
    checkNewRow [1,6,9,7,16,8] 0 = true := by
  decide

private theorem row_031 :
    checkNewRow [1,6,9,8,17,14] 0 = true := by
  decide

private theorem row_032 :
    checkNewRow [1,6,9,8,17,15] 0 = true := by
  decide

private theorem row_033 :
    checkNewRow [1,6,9,8,17,16] 0 = true := by
  decide

private theorem row_034 :
    checkNewRow [1,6,9,8,18,17] 0 = true := by
  decide

private theorem row_035 :
    checkNewRow [1,6,9,8,18,18] 0 = true := by
  decide

private theorem row_036 :
    checkNewRow [1,8,10,0,14,1] 0 = true := by
  decide

private theorem row_037 :
    checkNewRow [1,9,10,17,5,2] 0 = true := by
  decide

private theorem row_038 :
    checkNewRow [1,9,10,17,5,3] 0 = true := by
  decide

private theorem row_039 :
    checkNewRow [1,9,10,17,5,5] 0 = true := by
  decide

private theorem row_040 :
    checkNewRow [1,9,10,17,6,4] 0 = true := by
  decide

private theorem row_041 :
    checkNewRow [1,9,10,17,6,6] 0 = true := by
  decide

private theorem row_042 :
    checkNewRow [1,9,10,17,6,9] 0 = true := by
  decide

private theorem row_043 :
    checkNewRow [1,9,10,17,6,10] 0 = true := by
  decide

private theorem row_044 :
    checkNewRow [1,9,10,17,6,12] 0 = true := by
  decide

private theorem row_045 :
    checkNewRow [1,9,10,17,6,14] 0 = true := by
  decide

private theorem row_046 :
    checkNewRow [1,9,10,18,7,12] 0 = true := by
  decide

private theorem row_047 :
    checkNewRow [1,9,10,18,7,13] 0 = true := by
  decide

private theorem row_048 :
    checkNewRow [1,9,10,18,8,9] 0 = true := by
  decide

private theorem row_049 :
    checkNewRow [1,9,10,18,8,14] 0 = true := by
  decide

private theorem row_050 :
    checkNewRow [1,9,10,18,8,15] 0 = true := by
  decide

private theorem row_051 :
    checkNewRow [1,9,12,0,18,10] 0 = true := by
  decide

private theorem row_052 :
    checkNewRow [1,13,7,17,8,9] 0 = true := by
  decide

private theorem row_053 :
    checkNewRow [1,13,7,17,8,14] 0 = true := by
  decide

private theorem row_054 :
    checkNewRow [1,13,7,17,8,15] 0 = true := by
  decide

private theorem row_055 :
    checkNewRow [1,13,7,18,10,2] 0 = true := by
  decide

private theorem row_056 :
    checkNewRow [1,13,7,18,10,3] 0 = true := by
  decide

private theorem row_057 :
    checkNewRow [1,13,7,18,11,4] 0 = true := by
  decide

private theorem row_058 :
    checkNewRow [1,13,7,18,11,5] 0 = true := by
  decide

private theorem row_059 :
    checkNewRow [1,14,10,7,5,12] 0 = true := by
  decide

private theorem row_060 :
    checkNewRow [1,14,10,7,5,13] 0 = true := by
  decide

private theorem row_061 :
    checkNewRow [1,14,10,7,5,15] 0 = true := by
  decide

private theorem row_062 :
    checkNewRow [1,14,10,7,6,9] 0 = true := by
  decide

private theorem row_063 :
    checkNewRow [1,14,10,7,6,14] 0 = true := by
  decide

private theorem row_064 :
    checkNewRow [1,14,10,7,6,16] 0 = true := by
  decide

private theorem row_065 :
    checkNewRow [1,14,10,7,7,0] 0 = true := by
  decide

private theorem row_066 :
    checkNewRow [1,14,10,7,7,2] 0 = true := by
  decide

private theorem row_067 :
    checkNewRow [1,14,10,7,7,4] 0 = true := by
  decide

private theorem row_068 :
    checkNewRow [1,14,10,8,8,2] 0 = true := by
  decide

private theorem row_069 :
    checkNewRow [1,14,10,8,8,3] 0 = true := by
  decide

private theorem row_070 :
    checkNewRow [1,14,10,8,9,4] 0 = true := by
  decide

private theorem row_071 :
    checkNewRow [1,14,10,8,9,5] 0 = true := by
  decide

private theorem row_072 :
    checkNewRow [1,14,11,9,15,10] 0 = true := by
  decide

private theorem row_073 :
    checkNewRow [1,14,11,9,15,11] 0 = true := by
  decide

private theorem row_074 :
    checkNewRow [1,14,11,9,15,12] 0 = true := by
  decide

private theorem row_075 :
    checkNewRow [1,14,11,9,15,14] 0 = true := by
  decide

private theorem row_076 :
    checkNewRow [1,14,11,9,16,11] 0 = true := by
  decide

private theorem row_077 :
    checkNewRow [1,14,11,9,16,13] 0 = true := by
  decide

private theorem row_078 :
    checkNewRow [1,14,11,10,18,0] 0 = true := by
  decide

private theorem row_079 :
    checkNewRow [2,5,17,14,14,11] 1 = true := by
  decide

private theorem row_080 :
    checkNewRow [2,5,17,14,14,14] 1 = true := by
  decide

private theorem row_081 :
    checkNewRow [2,5,17,14,15,12] 1 = true := by
  decide

private theorem row_082 :
    checkNewRow [2,5,17,14,15,13] 1 = true := by
  decide

private theorem row_083 :
    checkNewRow [2,5,17,14,15,14] 1 = true := by
  decide

private theorem row_084 :
    checkNewRow [2,8,1,2,6,5] 1 = true := by
  decide

private theorem row_085 :
    checkNewRow [2,8,1,2,6,7] 1 = true := by
  decide

private theorem row_086 :
    checkNewRow [2,8,1,4,11,4] 1 = true := by
  decide

private theorem row_087 :
    checkNewRow [2,8,1,4,11,5] 1 = true := by
  decide

private theorem row_088 :
    checkNewRow [2,8,1,4,11,6] 1 = true := by
  decide

private theorem row_089 :
    checkNewRow [2,8,1,4,11,7] 1 = true := by
  decide

private theorem row_090 :
    checkNewRow [2,8,1,4,11,9] 1 = true := by
  decide

private theorem row_091 :
    checkNewRow [2,8,1,4,13,9] 1 = true := by
  decide

private theorem row_092 :
    checkNewRow [2,8,1,4,13,10] 1 = true := by
  decide

private theorem row_093 :
    checkNewRow [2,8,1,4,13,12] 1 = true := by
  decide

private theorem row_094 :
    checkNewRow [2,10,11,10,18,0] 1 = true := by
  decide

private theorem row_095 :
    checkNewRow [2,10,11,10,18,1] 1 = true := by
  decide

private theorem row_096 :
    checkNewRow [2,10,11,10,18,3] 1 = true := by
  decide

private theorem row_097 :
    checkNewRow [2,10,11,10,18,6] 1 = true := by
  decide

private theorem row_098 :
    checkNewRow [2,10,11,13,0,16] 1 = true := by
  decide

private theorem row_099 :
    checkNewRow [2,10,11,13,0,17] 1 = true := by
  decide

private theorem row_100 :
    checkNewRow [2,10,11,13,0,18] 1 = true := by
  decide

private theorem row_101 :
    checkNewRow [2,10,11,13,3,1] 1 = true := by
  decide

private theorem row_102 :
    checkNewRow [2,10,11,13,3,2] 1 = true := by
  decide

private theorem row_103 :
    checkNewRow [2,10,11,13,3,3] 4 = true := by
  decide

private theorem row_104 :
    checkNewRow [2,10,11,13,3,4] 4 = true := by
  decide

private theorem row_105 :
    checkNewRow [2,10,13,15,15,10] 1 = true := by
  decide

private theorem row_106 :
    checkNewRow [2,10,13,15,15,11] 1 = true := by
  decide

private theorem row_107 :
    checkNewRow [2,10,13,15,15,13] 1 = true := by
  decide

private theorem row_108 :
    checkNewRow [2,10,13,15,17,15] 1 = true := by
  decide

private theorem row_109 :
    checkNewRow [2,10,13,15,17,16] 1 = true := by
  decide

private theorem row_110 :
    checkNewRow [2,10,13,15,17,18] 1 = true := by
  decide

private theorem row_111 :
    checkNewRow [2,10,13,15,18,1] 1 = true := by
  decide

private theorem row_112 :
    checkNewRow [2,10,13,15,18,4] 1 = true := by
  decide

private theorem row_113 :
    checkNewRow [2,10,13,15,18,9] 1 = true := by
  decide

private theorem row_114 :
    checkNewRow [2,10,13,18,0,11] 0 = true := by
  decide

private theorem row_115 :
    checkNewRow [2,10,13,18,0,12] 0 = true := by
  decide

private theorem row_116 :
    checkNewRow [2,10,13,18,0,13] 0 = true := by
  decide

private theorem row_117 :
    checkNewRow [2,10,13,18,0,14] 0 = true := by
  decide

private theorem row_118 :
    checkNewRow [2,10,13,18,2,16] 0 = true := by
  decide

private theorem row_119 :
    checkNewRow [2,10,13,18,2,17] 0 = true := by
  decide

private theorem row_120 :
    checkNewRow [2,10,13,18,2,18] 0 = true := by
  decide

private theorem row_121 :
    checkNewRow [2,10,13,18,3,2] 0 = true := by
  decide

private theorem row_122 :
    checkNewRow [2,12,16,12,15,15] 1 = true := by
  decide

private theorem row_123 :
    checkNewRow [2,12,16,12,15,16] 1 = true := by
  decide

private theorem row_124 :
    checkNewRow [2,12,16,12,15,18] 0 = true := by
  decide

private theorem row_125 :
    checkNewRow [2,12,16,12,18,0] 1 = true := by
  decide

private theorem row_126 :
    checkNewRow [2,12,16,12,18,1] 1 = true := by
  decide

private theorem row_127 :
    checkNewRow [2,12,16,12,18,3] 1 = true := by
  decide

private theorem row_128 :
    checkNewRow [2,12,16,12,18,6] 1 = true := by
  decide

private theorem row_129 :
    checkNewRow [2,12,18,15,10,11] 1 = true := by
  decide

private theorem row_130 :
    checkNewRow [2,12,18,15,10,13] 1 = true := by
  decide

private theorem row_131 :
    checkNewRow [2,12,18,15,12,16] 1 = true := by
  decide

private theorem row_132 :
    checkNewRow [2,12,18,15,12,18] 1 = true := by
  decide

private theorem row_133 :
    checkNewRow [2,12,18,15,13,1] 1 = true := by
  decide

private theorem row_134 :
    checkNewRow [2,12,18,17,15,10] 1 = true := by
  decide

private theorem row_135 :
    checkNewRow [2,12,18,17,15,11] 1 = true := by
  decide

private theorem row_136 :
    checkNewRow [2,12,18,17,15,13] 1 = true := by
  decide

private theorem row_137 :
    checkNewRow [2,12,18,17,17,15] 1 = true := by
  decide

private theorem row_138 :
    checkNewRow [2,12,18,17,17,16] 1 = true := by
  decide

private theorem row_139 :
    checkNewRow [2,12,18,17,17,18] 1 = true := by
  decide

private theorem row_140 :
    checkNewRow [2,12,18,17,18,1] 0 = true := by
  decide

private theorem row_141 :
    checkNewRow [2,12,18,17,18,4] 0 = true := by
  decide

private theorem row_142 :
    checkNewRow [2,12,18,17,18,9] 0 = true := by
  decide

private theorem row_143 :
    checkNewRow [2,17,0,2,8,4] 1 = true := by
  decide

private theorem row_144 :
    checkNewRow [3,6,16,14,18,9] 1 = true := by
  decide

private theorem row_145 :
    checkNewRow [3,6,16,14,18,11] 1 = true := by
  decide

private theorem row_146 :
    checkNewRow [3,6,16,17,1,5] 1 = true := by
  decide

private theorem row_147 :
    checkNewRow [3,6,16,17,1,7] 1 = true := by
  decide

private theorem row_148 :
    checkNewRow [3,6,16,17,3,10] 1 = true := by
  decide

private theorem row_149 :
    checkNewRow [3,6,16,17,3,12] 1 = true := by
  decide

private theorem row_150 :
    checkNewRow [3,9,1,15,11,4] 1 = true := by
  decide

private theorem row_151 :
    checkNewRow [3,9,1,15,11,7] 1 = true := by
  decide

private theorem row_152 :
    checkNewRow [3,9,1,15,11,11] 1 = true := by
  decide

private theorem row_153 :
    checkNewRow [3,9,1,15,13,9] 1 = true := by
  decide

private theorem row_154 :
    checkNewRow [3,9,1,15,13,12] 1 = true := by
  decide

private theorem row_155 :
    checkNewRow [3,9,1,15,14,1] 1 = true := by
  decide

private theorem row_156 :
    checkNewRow [3,9,1,15,14,3] 1 = true := by
  decide

private theorem row_157 :
    checkNewRow [3,9,1,15,14,4] 1 = true := by
  decide

private theorem row_158 :
    checkNewRow [3,9,1,15,14,9] 1 = true := by
  decide

private theorem row_159 :
    checkNewRow [3,9,1,17,16,4] 1 = true := by
  decide

private theorem row_160 :
    checkNewRow [3,9,1,17,16,6] 1 = true := by
  decide

private theorem row_161 :
    checkNewRow [3,9,1,17,18,9] 1 = true := by
  decide

private theorem row_162 :
    checkNewRow [3,9,1,17,18,11] 1 = true := by
  decide

private theorem row_163 :
    checkNewRow [3,9,4,0,12,2] 1 = true := by
  decide

private theorem row_164 :
    checkNewRow [3,9,4,0,12,4] 1 = true := by
  decide

private theorem row_165 :
    checkNewRow [3,9,4,0,12,6] 1 = true := by
  decide

private theorem row_166 :
    checkNewRow [3,9,4,0,12,9] 1 = true := by
  decide

private theorem row_167 :
    checkNewRow [3,9,4,0,14,4] 1 = true := by
  decide

private theorem row_168 :
    checkNewRow [3,9,4,0,14,7] 1 = true := by
  decide

private theorem row_169 :
    checkNewRow [3,9,4,2,17,1] 1 = true := by
  decide

private theorem row_170 :
    checkNewRow [4,11,15,10,10,4] 2 = true := by
  decide

private theorem row_171 :
    checkNewRow [4,16,2,4,12,10] 2 = true := by
  decide

private theorem row_172 :
    checkNewRow [4,16,2,4,12,11] 2 = true := by
  decide

private theorem row_173 :
    checkNewRow [4,16,2,4,12,14] 2 = true := by
  decide

private theorem row_174 :
    checkNewRow [4,16,2,4,12,15] 2 = true := by
  decide

private theorem row_175 :
    checkNewRow [4,16,2,9,2,9] 2 = true := by
  decide

private theorem row_176 :
    checkNewRow [4,16,2,9,2,10] 2 = true := by
  decide

private theorem row_177 :
    checkNewRow [4,16,2,9,2,11] 2 = true := by
  decide

private theorem row_178 :
    checkNewRow [4,16,2,9,2,14] 2 = true := by
  decide

private theorem row_179 :
    checkNewRow [4,16,2,9,2,15] 2 = true := by
  decide

private theorem row_180 :
    checkNewRow [4,16,2,9,2,16] 2 = true := by
  decide

private theorem row_181 :
    checkNewRow [4,16,2,9,7,0] 2 = true := by
  decide

private theorem row_182 :
    checkNewRow [4,16,2,9,7,1] 2 = true := by
  decide

private theorem row_183 :
    checkNewRow [4,16,2,9,7,5] 2 = true := by
  decide

private theorem row_184 :
    checkNewRow [4,16,2,9,7,6] 2 = true := by
  decide

private theorem row_185 :
    checkNewRow [5,1,4,2,17,2] 2 = true := by
  decide

private theorem row_186 :
    checkNewRow [5,1,4,2,17,3] 2 = true := by
  decide

private theorem row_187 :
    checkNewRow [5,1,4,2,17,7] 2 = true := by
  decide

private theorem row_188 :
    checkNewRow [5,1,4,2,17,8] 2 = true := by
  decide

private theorem row_189 :
    checkNewRow [5,1,4,2,17,14] 2 = true := by
  decide

private theorem row_190 :
    checkNewRow [5,1,4,7,2,13] 2 = true := by
  decide

private theorem row_191 :
    checkNewRow [5,1,4,7,2,14] 2 = true := by
  decide

private theorem row_192 :
    checkNewRow [5,1,4,7,2,17] 2 = true := by
  decide

private theorem row_193 :
    checkNewRow [5,1,4,7,2,18] 0 = true := by
  decide

private theorem row_194 :
    checkNewRow [5,1,4,7,7,3] 2 = true := by
  decide

private theorem row_195 :
    checkNewRow [5,1,4,7,7,4] 2 = true := by
  decide

private theorem row_196 :
    checkNewRow [5,1,4,7,7,7] 5 = true := by
  decide

private theorem row_197 :
    checkNewRow [5,1,4,7,7,8] 5 = true := by
  decide

private theorem row_198 :
    checkNewRow [5,1,8,12,12,2] 2 = true := by
  decide

private theorem row_199 :
    checkNewRow [5,1,8,12,12,3] 2 = true := by
  decide

private theorem row_200 :
    checkNewRow [5,1,8,12,12,7] 2 = true := by
  decide

private theorem row_201 :
    checkNewRow [5,1,8,12,12,8] 2 = true := by
  decide

private theorem row_202 :
    checkNewRow [5,1,8,12,16,12] 2 = true := by
  decide

private theorem row_203 :
    checkNewRow [5,1,8,12,16,13] 2 = true := by
  decide

private theorem row_204 :
    checkNewRow [5,1,8,12,16,17] 2 = true := by
  decide

private theorem row_205 :
    checkNewRow [5,1,8,12,16,18] 2 = true := by
  decide

private theorem row_206 :
    checkNewRow [5,1,8,12,17,4] 2 = true := by
  decide

private theorem row_207 :
    checkNewRow [5,1,8,12,17,9] 2 = true := by
  decide

private theorem row_208 :
    checkNewRow [5,1,8,17,2,3] 1 = true := by
  decide

private theorem row_209 :
    checkNewRow [5,1,8,17,2,4] 1 = true := by
  decide

private theorem row_210 :
    checkNewRow [5,1,8,17,2,7] 1 = true := by
  decide

private theorem row_211 :
    checkNewRow [5,1,8,17,2,8] 1 = true := by
  decide

private theorem row_212 :
    checkNewRow [5,1,8,17,6,13] 1 = true := by
  decide

private theorem row_213 :
    checkNewRow [5,1,8,17,6,14] 1 = true := by
  decide

private theorem row_214 :
    checkNewRow [5,1,8,17,6,17] 1 = true := by
  decide

private theorem row_215 :
    checkNewRow [5,1,8,17,6,18] 0 = true := by
  decide

private theorem row_216 :
    checkNewRow [5,1,8,17,7,4] 1 = true := by
  decide

private theorem row_217 :
    checkNewRow [5,5,14,6,12,12] 2 = true := by
  decide

private theorem row_218 :
    checkNewRow [5,5,14,6,12,13] 2 = true := by
  decide

private theorem row_219 :
    checkNewRow [5,5,14,6,12,17] 1 = true := by
  decide

private theorem row_220 :
    checkNewRow [5,5,14,6,12,18] 1 = true := by
  decide

private theorem row_221 :
    checkNewRow [5,5,14,6,17,2] 2 = true := by
  decide

private theorem row_222 :
    checkNewRow [5,5,14,6,17,3] 2 = true := by
  decide

private theorem row_223 :
    checkNewRow [5,5,14,6,17,7] 2 = true := by
  decide

private theorem row_224 :
    checkNewRow [5,5,14,6,17,8] 2 = true := by
  decide

private theorem row_225 :
    checkNewRow [5,5,14,6,17,14] 2 = true := by
  decide

private theorem row_226 :
    checkNewRow [5,5,18,12,2,3] 2 = true := by
  decide

private theorem row_227 :
    checkNewRow [5,5,18,12,2,4] 2 = true := by
  decide

private theorem row_228 :
    checkNewRow [5,5,18,12,2,7] 2 = true := by
  decide

private theorem row_229 :
    checkNewRow [5,5,18,12,2,8] 2 = true := by
  decide

private theorem row_230 :
    checkNewRow [5,5,18,12,6,13] 2 = true := by
  decide

private theorem row_231 :
    checkNewRow [5,5,18,12,6,14] 2 = true := by
  decide

private theorem row_232 :
    checkNewRow [5,5,18,12,6,17] 2 = true := by
  decide

private theorem row_233 :
    checkNewRow [5,5,18,12,6,18] 2 = true := by
  decide

private theorem row_234 :
    checkNewRow [5,5,18,12,7,4] 2 = true := by
  decide

private theorem row_235 :
    checkNewRow [5,5,18,16,12,2] 2 = true := by
  decide

private theorem row_236 :
    checkNewRow [5,5,18,16,12,3] 2 = true := by
  decide

private theorem row_237 :
    checkNewRow [5,5,18,16,12,7] 2 = true := by
  decide

private theorem row_238 :
    checkNewRow [5,5,18,16,12,8] 2 = true := by
  decide

private theorem row_239 :
    checkNewRow [5,5,18,16,16,12] 2 = true := by
  decide

private theorem row_240 :
    checkNewRow [5,5,18,16,16,13] 2 = true := by
  decide

private theorem row_241 :
    checkNewRow [5,5,18,16,16,17] 2 = true := by
  decide

private theorem row_242 :
    checkNewRow [5,5,18,16,16,18] 2 = true := by
  decide

private theorem row_243 :
    checkNewRow [5,5,18,16,17,4] 1 = true := by
  decide

private theorem row_244 :
    checkNewRow [5,5,18,16,17,9] 1 = true := by
  decide

private theorem row_245 :
    checkNewRow [5,14,1,4,16,9] 2 = true := by
  decide

private theorem row_246 :
    checkNewRow [5,18,11,4,6,9] 0 = true := by
  decide

private theorem row_247 :
    checkNewRow [5,18,11,4,6,14] 0 = true := by
  decide

private theorem row_248 :
    checkNewRow [5,18,11,9,6,4] 0 = true := by
  decide

private theorem row_249 :
    checkNewRow [6,13,13,10,18,0] 2 = true := by
  decide

private theorem row_250 :
    checkNewRow [6,13,13,10,18,4] 2 = true := by
  decide

private theorem row_251 :
    checkNewRow [6,13,13,15,3,10] 2 = true := by
  decide

private theorem row_252 :
    checkNewRow [6,13,13,15,3,15] 2 = true := by
  decide

private theorem row_253 :
    checkNewRow [6,13,13,15,8,0] 2 = true := by
  decide

private theorem row_254 :
    checkNewRow [6,13,13,15,8,5] 2 = true := by
  decide

private theorem row_255 :
    checkNewRow [6,13,18,0,9,9] 0 = true := by
  decide

private theorem row_256 :
    checkNewRow [6,13,18,0,9,14] 0 = true := by
  decide

private theorem row_257 :
    checkNewRow [6,13,18,0,9,18] 0 = true := by
  decide

private theorem row_258 :
    checkNewRow [6,13,18,0,14,0] 0 = true := by
  decide

private theorem row_259 :
    checkNewRow [6,13,18,0,14,4] 0 = true := by
  decide

private theorem row_260 :
    checkNewRow [6,13,18,0,14,14] 0 = true := by
  decide

private theorem row_261 :
    checkNewRow [6,13,18,0,14,17] 0 = true := by
  decide

private theorem row_262 :
    checkNewRow [6,13,18,0,14,18] 0 = true := by
  decide

private theorem row_263 :
    checkNewRow [6,13,18,0,18,10] 0 = true := by
  decide

private theorem row_264 :
    checkNewRow [6,13,18,0,18,14] 0 = true := by
  decide

private theorem row_265 :
    checkNewRow [6,13,18,5,4,0] 0 = true := by
  decide

private theorem row_266 :
    checkNewRow [6,13,18,5,4,5] 0 = true := by
  decide

private theorem row_267 :
    checkNewRow [6,13,18,5,8,10] 0 = true := by
  decide

private theorem row_268 :
    checkNewRow [6,13,18,5,8,15] 0 = true := by
  decide

private theorem row_269 :
    checkNewRow [6,18,3,11,3,10] 2 = true := by
  decide

private theorem row_270 :
    checkNewRow [6,18,3,11,3,15] 2 = true := by
  decide

private theorem row_271 :
    checkNewRow [6,18,3,11,4,4] 2 = true := by
  decide

private theorem row_272 :
    checkNewRow [6,18,3,11,4,8] 2 = true := by
  decide

private theorem row_273 :
    checkNewRow [6,18,3,11,8,0] 2 = true := by
  decide

private theorem row_274 :
    checkNewRow [6,18,3,11,8,5] 2 = true := by
  decide

private theorem row_275 :
    checkNewRow [6,18,3,11,9,4] 2 = true := by
  decide

private theorem row_276 :
    checkNewRow [6,18,3,11,9,7] 2 = true := by
  decide

private theorem row_277 :
    checkNewRow [6,18,3,11,9,8] 2 = true := by
  decide

private theorem row_278 :
    checkNewRow [6,18,3,11,9,9] 2 = true := by
  decide

private theorem row_279 :
    checkNewRow [6,18,3,15,13,10] 2 = true := by
  decide

private theorem row_280 :
    checkNewRow [6,18,3,15,13,14] 2 = true := by
  decide

private theorem row_281 :
    checkNewRow [6,18,3,15,18,0] 2 = true := by
  decide

private theorem row_282 :
    checkNewRow [6,18,3,15,18,4] 2 = true := by
  decide

private theorem row_283 :
    checkNewRow [6,18,8,1,4,0] 0 = true := by
  decide

private theorem row_284 :
    checkNewRow [6,18,8,1,4,5] 2 = true := by
  decide

private theorem row_285 :
    checkNewRow [6,18,8,1,4,9] 2 = true := by
  decide

private theorem row_286 :
    checkNewRow [6,18,8,1,4,14] 2 = true := by
  decide

private theorem row_287 :
    checkNewRow [6,18,8,1,4,18] 2 = true := by
  decide

private theorem row_288 :
    checkNewRow [6,18,8,1,8,10] 2 = true := by
  decide

private theorem row_289 :
    checkNewRow [6,18,8,1,8,15] 2 = true := by
  decide

private theorem row_290 :
    checkNewRow [6,18,8,5,14,0] 0 = true := by
  decide

private theorem row_291 :
    checkNewRow [6,18,8,5,14,4] 2 = true := by
  decide

private theorem row_292 :
    checkNewRow [6,18,8,5,18,10] 0 = true := by
  decide

private theorem row_293 :
    checkNewRow [6,18,8,5,18,14] 0 = true := by
  decide

private theorem row_294 :
    checkNewRow [9,12,5,9,5,1] 3 = true := by
  decide

private theorem row_295 :
    checkNewRow [9,12,5,9,5,3] 3 = true := by
  decide

private theorem row_296 :
    checkNewRow [9,12,5,9,5,9] 3 = true := by
  decide

private theorem row_297 :
    checkNewRow [9,12,5,9,5,10] 3 = true := by
  decide

private theorem row_298 :
    checkNewRow [9,12,5,9,5,12] 3 = true := by
  decide

private theorem row_299 :
    checkNewRow [9,12,5,18,5,1] 3 = true := by
  decide

private theorem row_300 :
    checkNewRow [9,12,5,18,5,3] 3 = true := by
  decide

private theorem row_301 :
    checkNewRow [9,12,5,18,5,9] 3 = true := by
  decide

private theorem row_302 :
    checkNewRow [9,12,5,18,5,10] 3 = true := by
  decide

private theorem row_303 :
    checkNewRow [9,12,5,18,5,12] 3 = true := by
  decide

private theorem row_304 :
    checkNewRow [9,12,5,18,14,1] 3 = true := by
  decide

private theorem row_305 :
    checkNewRow [9,12,5,18,14,3] 3 = true := by
  decide

private theorem row_306 :
    checkNewRow [9,12,5,18,14,10] 3 = true := by
  decide

private theorem row_307 :
    checkNewRow [9,12,5,18,14,12] 3 = true := by
  decide

private theorem row_308 :
    checkNewRow [9,12,14,18,5,1] 0 = true := by
  decide

private theorem row_309 :
    checkNewRow [9,12,14,18,5,3] 0 = true := by
  decide

private theorem row_310 :
    checkNewRow [9,12,14,18,5,9] 0 = true := by
  decide

private theorem row_311 :
    checkNewRow [9,12,14,18,5,10] 0 = true := by
  decide

private theorem row_312 :
    checkNewRow [9,12,14,18,5,12] 0 = true := by
  decide

private theorem row_313 :
    checkNewRow [9,12,14,18,14,1] 0 = true := by
  decide

private theorem row_314 :
    checkNewRow [9,12,14,18,14,3] 0 = true := by
  decide

private theorem row_315 :
    checkNewRow [9,12,14,18,14,10] 0 = true := by
  decide

private theorem row_316 :
    checkNewRow [9,12,14,18,14,12] 0 = true := by
  decide

private theorem row_317 :
    checkNewRow [10,2,8,5,14,6] 3 = true := by
  decide

private theorem row_318 :
    checkNewRow [10,2,8,5,14,8] 3 = true := by
  decide

private theorem row_319 :
    checkNewRow [10,2,8,5,14,15] 3 = true := by
  decide

private theorem row_320 :
    checkNewRow [10,2,8,5,14,17] 3 = true := by
  decide

private theorem row_321 :
    checkNewRow [10,2,8,5,15,9] 3 = true := by
  decide

private theorem row_322 :
    checkNewRow [10,2,8,14,5,6] 3 = true := by
  decide

private theorem row_323 :
    checkNewRow [10,2,8,14,5,8] 3 = true := by
  decide

private theorem row_324 :
    checkNewRow [10,2,8,14,5,15] 3 = true := by
  decide

private theorem row_325 :
    checkNewRow [10,2,8,14,5,17] 1 = true := by
  decide

private theorem row_326 :
    checkNewRow [10,2,8,14,14,6] 4 = true := by
  decide

private theorem row_327 :
    checkNewRow [10,2,8,14,14,8] 4 = true := by
  decide

private theorem row_328 :
    checkNewRow [10,2,8,14,14,15] 6 = true := by
  decide

private theorem row_329 :
    checkNewRow [10,2,8,14,14,17] 6 = true := by
  decide

private theorem row_330 :
    checkNewRow [10,2,17,5,5,6] 3 = true := by
  decide

private theorem row_331 :
    checkNewRow [10,2,17,5,5,8] 3 = true := by
  decide

private theorem row_332 :
    checkNewRow [10,2,17,5,5,15] 3 = true := by
  decide

private theorem row_333 :
    checkNewRow [10,2,17,5,5,17] 3 = true := by
  decide

private theorem row_334 :
    checkNewRow [10,2,17,5,14,6] 3 = true := by
  decide

private theorem row_335 :
    checkNewRow [10,2,17,5,14,8] 3 = true := by
  decide

private theorem row_336 :
    checkNewRow [10,2,17,5,14,15] 3 = true := by
  decide

private theorem row_337 :
    checkNewRow [10,2,17,5,14,17] 3 = true := by
  decide

private theorem row_338 :
    checkNewRow [10,2,17,5,15,9] 3 = true := by
  decide

private theorem row_339 :
    checkNewRow [10,2,17,14,5,6] 2 = true := by
  decide

private theorem row_340 :
    checkNewRow [10,2,17,14,5,8] 2 = true := by
  decide

private theorem row_341 :
    checkNewRow [10,2,17,14,5,15] 2 = true := by
  decide

private theorem row_342 :
    checkNewRow [10,2,17,14,5,17] 2 = true := by
  decide

private theorem row_343 :
    checkNewRow [10,2,17,14,14,6] 2 = true := by
  decide

private theorem row_344 :
    checkNewRow [10,2,17,14,14,8] 2 = true := by
  decide

private theorem row_345 :
    checkNewRow [10,2,17,14,14,15] 2 = true := by
  decide

private theorem row_346 :
    checkNewRow [10,2,17,14,14,17] 1 = true := by
  decide

private theorem row_347 :
    checkNewRow [10,2,17,14,15,9] 2 = true := by
  decide

private theorem row_348 :
    checkNewRow [10,11,8,14,5,6] 3 = true := by
  decide

private theorem row_349 :
    checkNewRow [10,11,8,14,5,8] 3 = true := by
  decide

private theorem row_350 :
    checkNewRow [10,11,8,14,5,15] 2 = true := by
  decide

private theorem row_351 :
    checkNewRow [10,11,8,14,5,17] 2 = true := by
  decide

private theorem row_352 :
    checkNewRow [10,11,8,14,14,6] 3 = true := by
  decide

private theorem row_353 :
    checkNewRow [10,11,8,14,14,8] 3 = true := by
  decide

private theorem row_354 :
    checkNewRow [10,11,8,14,14,15] 3 = true := by
  decide

private theorem row_355 :
    checkNewRow [10,11,8,14,14,17] 3 = true := by
  decide

private theorem row_356 :
    checkNewRow [10,11,8,14,15,9] 3 = true := by
  decide

private theorem row_357 :
    checkNewRow [10,11,17,5,5,6] 3 = true := by
  decide

private theorem row_358 :
    checkNewRow [10,11,17,5,5,8] 3 = true := by
  decide

private theorem row_359 :
    checkNewRow [10,11,17,5,5,15] 3 = true := by
  decide

private theorem row_360 :
    checkNewRow [10,11,17,5,5,17] 3 = true := by
  decide

private theorem row_361 :
    checkNewRow [10,11,17,5,14,6] 3 = true := by
  decide

private theorem row_362 :
    checkNewRow [10,11,17,5,14,8] 3 = true := by
  decide

private theorem row_363 :
    checkNewRow [10,11,17,5,14,15] 3 = true := by
  decide

private theorem row_364 :
    checkNewRow [10,11,17,5,14,17] 3 = true := by
  decide

private theorem row_365 :
    checkNewRow [10,11,17,5,15,9] 3 = true := by
  decide

private theorem row_366 :
    checkNewRow [10,11,17,14,5,6] 3 = true := by
  decide

private theorem row_367 :
    checkNewRow [10,11,17,14,5,8] 3 = true := by
  decide

private theorem row_368 :
    checkNewRow [10,11,17,14,5,15] 3 = true := by
  decide

private theorem row_369 :
    checkNewRow [10,11,17,14,5,17] 3 = true := by
  decide

private theorem row_370 :
    checkNewRow [10,11,17,14,14,6] 3 = true := by
  decide

private theorem row_371 :
    checkNewRow [10,11,17,14,14,8] 3 = true := by
  decide

private theorem row_372 :
    checkNewRow [10,11,17,14,14,15] 3 = true := by
  decide

private theorem row_373 :
    checkNewRow [10,11,17,14,14,17] 3 = true := by
  decide

private theorem row_374 :
    checkNewRow [10,11,17,14,15,9] 2 = true := by
  decide

private theorem row_375 :
    checkNewRow [11,8,3,9,13,0] 3 = true := by
  decide

private theorem row_376 :
    checkNewRow [11,8,3,9,13,9] 3 = true := by
  decide

private theorem row_377 :
    checkNewRow [11,17,3,9,13,0] 1 = true := by
  decide

private theorem row_378 :
    checkNewRow [11,17,3,9,13,9] 1 = true := by
  decide

private theorem row_379 :
    checkNewRow [13,7,8,2,17,1] 3 = true := by
  decide

private theorem row_380 :
    checkNewRow [13,7,8,2,17,10] 3 = true := by
  decide

private theorem row_381 :
    checkNewRow [13,7,8,11,8,1] 3 = true := by
  decide

private theorem row_382 :
    checkNewRow [13,7,8,11,8,10] 3 = true := by
  decide

private theorem row_383 :
    checkNewRow [13,7,8,11,17,1] 3 = true := by
  decide

private theorem row_384 :
    checkNewRow [13,7,8,11,17,10] 3 = true := by
  decide

private theorem row_385 :
    checkNewRow [13,7,17,2,8,1] 1 = true := by
  decide

private theorem row_386 :
    checkNewRow [13,7,17,2,8,10] 1 = true := by
  decide

private theorem row_387 :
    checkNewRow [13,7,17,2,9,9] 1 = true := by
  decide

private theorem row_388 :
    checkNewRow [13,7,17,2,9,16] 1 = true := by
  decide

private theorem row_389 :
    checkNewRow [13,7,17,2,9,17] 1 = true := by
  decide

private theorem row_390 :
    checkNewRow [13,7,17,2,17,1] 1 = true := by
  decide

private theorem row_391 :
    checkNewRow [13,7,17,2,17,10] 1 = true := by
  decide

private theorem row_392 :
    checkNewRow [13,7,17,11,8,1] 1 = true := by
  decide

private theorem row_393 :
    checkNewRow [13,7,17,11,8,10] 1 = true := by
  decide

private theorem row_394 :
    checkNewRow [13,7,17,11,17,1] 1 = true := by
  decide

private theorem row_395 :
    checkNewRow [13,7,17,11,17,10] 1 = true := by
  decide

private theorem row_396 :
    checkNewRow [13,16,8,2,8,1] 3 = true := by
  decide

private theorem row_397 :
    checkNewRow [13,16,8,2,8,10] 3 = true := by
  decide

private theorem row_398 :
    checkNewRow [13,16,8,2,9,9] 3 = true := by
  decide

private theorem row_399 :
    checkNewRow [13,16,8,2,9,16] 3 = true := by
  decide

private theorem row_400 :
    checkNewRow [13,16,8,2,9,17] 3 = true := by
  decide

private theorem row_401 :
    checkNewRow [13,16,8,2,17,1] 3 = true := by
  decide

private theorem row_402 :
    checkNewRow [13,16,8,2,17,10] 3 = true := by
  decide

private theorem row_403 :
    checkNewRow [13,16,8,11,8,1] 3 = true := by
  decide

private theorem row_404 :
    checkNewRow [13,16,8,11,8,10] 3 = true := by
  decide

private theorem row_405 :
    checkNewRow [13,16,8,11,17,1] 3 = true := by
  decide

private theorem row_406 :
    checkNewRow [13,16,8,11,17,10] 3 = true := by
  decide

private theorem row_407 :
    checkNewRow [13,16,17,2,8,1] 1 = true := by
  decide

private theorem row_408 :
    checkNewRow [13,16,17,2,8,10] 3 = true := by
  decide

private theorem row_409 :
    checkNewRow [13,16,17,2,9,9] 3 = true := by
  decide

private theorem row_410 :
    checkNewRow [13,16,17,2,9,16] 3 = true := by
  decide

private theorem row_411 :
    checkNewRow [13,16,17,2,9,17] 3 = true := by
  decide

private theorem row_412 :
    checkNewRow [13,16,17,2,17,1] 3 = true := by
  decide

private theorem row_413 :
    checkNewRow [13,16,17,2,17,10] 3 = true := by
  decide

private theorem row_414 :
    checkNewRow [13,16,17,11,8,1] 1 = true := by
  decide

private theorem row_415 :
    checkNewRow [13,16,17,11,8,10] 3 = true := by
  decide

private theorem row_416 :
    checkNewRow [13,16,17,11,17,1] 1 = true := by
  decide

private theorem row_417 :
    checkNewRow [13,16,17,11,17,10] 1 = true := by
  decide

theorem checked_new_rows :
    newRankTree.All (fun p r => checkNewRow p r = true) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, row_000, True.intro⟩, row_001, ⟨True.intro, row_002, True.intro⟩⟩, row_003, ⟨⟨True.intro, row_004, True.intro⟩, row_005, True.intro⟩⟩, row_006, ⟨⟨⟨True.intro, row_007, True.intro⟩, row_008, ⟨True.intro, row_009, True.intro⟩⟩, row_010, ⟨⟨True.intro, row_011, True.intro⟩, row_012, True.intro⟩⟩⟩, row_013, ⟨⟨⟨⟨True.intro, row_014, True.intro⟩, row_015, ⟨True.intro, row_016, True.intro⟩⟩, row_017, ⟨⟨True.intro, row_018, True.intro⟩, row_019, True.intro⟩⟩, row_020, ⟨⟨⟨True.intro, row_021, True.intro⟩, row_022, True.intro⟩, row_023, ⟨⟨True.intro, row_024, True.intro⟩, row_025, True.intro⟩⟩⟩⟩, row_026, ⟨⟨⟨⟨⟨True.intro, row_027, True.intro⟩, row_028, ⟨True.intro, row_029, True.intro⟩⟩, row_030, ⟨⟨True.intro, row_031, True.intro⟩, row_032, True.intro⟩⟩, row_033, ⟨⟨⟨True.intro, row_034, True.intro⟩, row_035, True.intro⟩, row_036, ⟨⟨True.intro, row_037, True.intro⟩, row_038, True.intro⟩⟩⟩, row_039, ⟨⟨⟨⟨True.intro, row_040, True.intro⟩, row_041, ⟨True.intro, row_042, True.intro⟩⟩, row_043, ⟨⟨True.intro, row_044, True.intro⟩, row_045, True.intro⟩⟩, row_046, ⟨⟨⟨True.intro, row_047, True.intro⟩, row_048, True.intro⟩, row_049, ⟨⟨True.intro, row_050, True.intro⟩, row_051, True.intro⟩⟩⟩⟩⟩, row_052, ⟨⟨⟨⟨⟨⟨True.intro, row_053, True.intro⟩, row_054, ⟨True.intro, row_055, True.intro⟩⟩, row_056, ⟨⟨True.intro, row_057, True.intro⟩, row_058, True.intro⟩⟩, row_059, ⟨⟨⟨True.intro, row_060, True.intro⟩, row_061, True.intro⟩, row_062, ⟨⟨True.intro, row_063, True.intro⟩, row_064, True.intro⟩⟩⟩, row_065, ⟨⟨⟨⟨True.intro, row_066, True.intro⟩, row_067, ⟨True.intro, row_068, True.intro⟩⟩, row_069, ⟨⟨True.intro, row_070, True.intro⟩, row_071, True.intro⟩⟩, row_072, ⟨⟨⟨True.intro, row_073, True.intro⟩, row_074, True.intro⟩, row_075, ⟨⟨True.intro, row_076, True.intro⟩, row_077, True.intro⟩⟩⟩⟩, row_078, ⟨⟨⟨⟨⟨True.intro, row_079, True.intro⟩, row_080, ⟨True.intro, row_081, True.intro⟩⟩, row_082, ⟨⟨True.intro, row_083, True.intro⟩, row_084, True.intro⟩⟩, row_085, ⟨⟨⟨True.intro, row_086, True.intro⟩, row_087, True.intro⟩, row_088, ⟨⟨True.intro, row_089, True.intro⟩, row_090, True.intro⟩⟩⟩, row_091, ⟨⟨⟨⟨True.intro, row_092, True.intro⟩, row_093, ⟨True.intro, row_094, True.intro⟩⟩, row_095, ⟨⟨True.intro, row_096, True.intro⟩, row_097, True.intro⟩⟩, row_098, ⟨⟨⟨True.intro, row_099, True.intro⟩, row_100, True.intro⟩, row_101, ⟨⟨True.intro, row_102, True.intro⟩, row_103, True.intro⟩⟩⟩⟩⟩⟩, row_104, ⟨⟨⟨⟨⟨⟨⟨True.intro, row_105, True.intro⟩, row_106, ⟨True.intro, row_107, True.intro⟩⟩, row_108, ⟨⟨True.intro, row_109, True.intro⟩, row_110, True.intro⟩⟩, row_111, ⟨⟨⟨True.intro, row_112, True.intro⟩, row_113, ⟨True.intro, row_114, True.intro⟩⟩, row_115, ⟨⟨True.intro, row_116, True.intro⟩, row_117, True.intro⟩⟩⟩, row_118, ⟨⟨⟨⟨True.intro, row_119, True.intro⟩, row_120, ⟨True.intro, row_121, True.intro⟩⟩, row_122, ⟨⟨True.intro, row_123, True.intro⟩, row_124, True.intro⟩⟩, row_125, ⟨⟨⟨True.intro, row_126, True.intro⟩, row_127, True.intro⟩, row_128, ⟨⟨True.intro, row_129, True.intro⟩, row_130, True.intro⟩⟩⟩⟩, row_131, ⟨⟨⟨⟨⟨True.intro, row_132, True.intro⟩, row_133, ⟨True.intro, row_134, True.intro⟩⟩, row_135, ⟨⟨True.intro, row_136, True.intro⟩, row_137, True.intro⟩⟩, row_138, ⟨⟨⟨True.intro, row_139, True.intro⟩, row_140, True.intro⟩, row_141, ⟨⟨True.intro, row_142, True.intro⟩, row_143, True.intro⟩⟩⟩, row_144, ⟨⟨⟨⟨True.intro, row_145, True.intro⟩, row_146, ⟨True.intro, row_147, True.intro⟩⟩, row_148, ⟨⟨True.intro, row_149, True.intro⟩, row_150, True.intro⟩⟩, row_151, ⟨⟨⟨True.intro, row_152, True.intro⟩, row_153, True.intro⟩, row_154, ⟨⟨True.intro, row_155, True.intro⟩, row_156, True.intro⟩⟩⟩⟩⟩, row_157, ⟨⟨⟨⟨⟨⟨True.intro, row_158, True.intro⟩, row_159, ⟨True.intro, row_160, True.intro⟩⟩, row_161, ⟨⟨True.intro, row_162, True.intro⟩, row_163, True.intro⟩⟩, row_164, ⟨⟨⟨True.intro, row_165, True.intro⟩, row_166, True.intro⟩, row_167, ⟨⟨True.intro, row_168, True.intro⟩, row_169, True.intro⟩⟩⟩, row_170, ⟨⟨⟨⟨True.intro, row_171, True.intro⟩, row_172, ⟨True.intro, row_173, True.intro⟩⟩, row_174, ⟨⟨True.intro, row_175, True.intro⟩, row_176, True.intro⟩⟩, row_177, ⟨⟨⟨True.intro, row_178, True.intro⟩, row_179, True.intro⟩, row_180, ⟨⟨True.intro, row_181, True.intro⟩, row_182, True.intro⟩⟩⟩⟩, row_183, ⟨⟨⟨⟨⟨True.intro, row_184, True.intro⟩, row_185, ⟨True.intro, row_186, True.intro⟩⟩, row_187, ⟨⟨True.intro, row_188, True.intro⟩, row_189, True.intro⟩⟩, row_190, ⟨⟨⟨True.intro, row_191, True.intro⟩, row_192, True.intro⟩, row_193, ⟨⟨True.intro, row_194, True.intro⟩, row_195, True.intro⟩⟩⟩, row_196, ⟨⟨⟨⟨True.intro, row_197, True.intro⟩, row_198, ⟨True.intro, row_199, True.intro⟩⟩, row_200, ⟨⟨True.intro, row_201, True.intro⟩, row_202, True.intro⟩⟩, row_203, ⟨⟨⟨True.intro, row_204, True.intro⟩, row_205, True.intro⟩, row_206, ⟨⟨True.intro, row_207, True.intro⟩, row_208, True.intro⟩⟩⟩⟩⟩⟩⟩, row_209, ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, row_210, True.intro⟩, row_211, ⟨True.intro, row_212, True.intro⟩⟩, row_213, ⟨⟨True.intro, row_214, True.intro⟩, row_215, True.intro⟩⟩, row_216, ⟨⟨⟨True.intro, row_217, True.intro⟩, row_218, ⟨True.intro, row_219, True.intro⟩⟩, row_220, ⟨⟨True.intro, row_221, True.intro⟩, row_222, True.intro⟩⟩⟩, row_223, ⟨⟨⟨⟨True.intro, row_224, True.intro⟩, row_225, ⟨True.intro, row_226, True.intro⟩⟩, row_227, ⟨⟨True.intro, row_228, True.intro⟩, row_229, True.intro⟩⟩, row_230, ⟨⟨⟨True.intro, row_231, True.intro⟩, row_232, True.intro⟩, row_233, ⟨⟨True.intro, row_234, True.intro⟩, row_235, True.intro⟩⟩⟩⟩, row_236, ⟨⟨⟨⟨⟨True.intro, row_237, True.intro⟩, row_238, ⟨True.intro, row_239, True.intro⟩⟩, row_240, ⟨⟨True.intro, row_241, True.intro⟩, row_242, True.intro⟩⟩, row_243, ⟨⟨⟨True.intro, row_244, True.intro⟩, row_245, True.intro⟩, row_246, ⟨⟨True.intro, row_247, True.intro⟩, row_248, True.intro⟩⟩⟩, row_249, ⟨⟨⟨⟨True.intro, row_250, True.intro⟩, row_251, ⟨True.intro, row_252, True.intro⟩⟩, row_253, ⟨⟨True.intro, row_254, True.intro⟩, row_255, True.intro⟩⟩, row_256, ⟨⟨⟨True.intro, row_257, True.intro⟩, row_258, True.intro⟩, row_259, ⟨⟨True.intro, row_260, True.intro⟩, row_261, True.intro⟩⟩⟩⟩⟩, row_262, ⟨⟨⟨⟨⟨⟨True.intro, row_263, True.intro⟩, row_264, ⟨True.intro, row_265, True.intro⟩⟩, row_266, ⟨⟨True.intro, row_267, True.intro⟩, row_268, True.intro⟩⟩, row_269, ⟨⟨⟨True.intro, row_270, True.intro⟩, row_271, True.intro⟩, row_272, ⟨⟨True.intro, row_273, True.intro⟩, row_274, True.intro⟩⟩⟩, row_275, ⟨⟨⟨⟨True.intro, row_276, True.intro⟩, row_277, ⟨True.intro, row_278, True.intro⟩⟩, row_279, ⟨⟨True.intro, row_280, True.intro⟩, row_281, True.intro⟩⟩, row_282, ⟨⟨⟨True.intro, row_283, True.intro⟩, row_284, True.intro⟩, row_285, ⟨⟨True.intro, row_286, True.intro⟩, row_287, True.intro⟩⟩⟩⟩, row_288, ⟨⟨⟨⟨⟨True.intro, row_289, True.intro⟩, row_290, ⟨True.intro, row_291, True.intro⟩⟩, row_292, ⟨⟨True.intro, row_293, True.intro⟩, row_294, True.intro⟩⟩, row_295, ⟨⟨⟨True.intro, row_296, True.intro⟩, row_297, True.intro⟩, row_298, ⟨⟨True.intro, row_299, True.intro⟩, row_300, True.intro⟩⟩⟩, row_301, ⟨⟨⟨⟨True.intro, row_302, True.intro⟩, row_303, ⟨True.intro, row_304, True.intro⟩⟩, row_305, ⟨⟨True.intro, row_306, True.intro⟩, row_307, True.intro⟩⟩, row_308, ⟨⟨⟨True.intro, row_309, True.intro⟩, row_310, True.intro⟩, row_311, ⟨⟨True.intro, row_312, True.intro⟩, row_313, True.intro⟩⟩⟩⟩⟩⟩, row_314, ⟨⟨⟨⟨⟨⟨⟨True.intro, row_315, True.intro⟩, row_316, ⟨True.intro, row_317, True.intro⟩⟩, row_318, ⟨⟨True.intro, row_319, True.intro⟩, row_320, True.intro⟩⟩, row_321, ⟨⟨⟨True.intro, row_322, True.intro⟩, row_323, True.intro⟩, row_324, ⟨⟨True.intro, row_325, True.intro⟩, row_326, True.intro⟩⟩⟩, row_327, ⟨⟨⟨⟨True.intro, row_328, True.intro⟩, row_329, ⟨True.intro, row_330, True.intro⟩⟩, row_331, ⟨⟨True.intro, row_332, True.intro⟩, row_333, True.intro⟩⟩, row_334, ⟨⟨⟨True.intro, row_335, True.intro⟩, row_336, True.intro⟩, row_337, ⟨⟨True.intro, row_338, True.intro⟩, row_339, True.intro⟩⟩⟩⟩, row_340, ⟨⟨⟨⟨⟨True.intro, row_341, True.intro⟩, row_342, ⟨True.intro, row_343, True.intro⟩⟩, row_344, ⟨⟨True.intro, row_345, True.intro⟩, row_346, True.intro⟩⟩, row_347, ⟨⟨⟨True.intro, row_348, True.intro⟩, row_349, True.intro⟩, row_350, ⟨⟨True.intro, row_351, True.intro⟩, row_352, True.intro⟩⟩⟩, row_353, ⟨⟨⟨⟨True.intro, row_354, True.intro⟩, row_355, ⟨True.intro, row_356, True.intro⟩⟩, row_357, ⟨⟨True.intro, row_358, True.intro⟩, row_359, True.intro⟩⟩, row_360, ⟨⟨⟨True.intro, row_361, True.intro⟩, row_362, True.intro⟩, row_363, ⟨⟨True.intro, row_364, True.intro⟩, row_365, True.intro⟩⟩⟩⟩⟩, row_366, ⟨⟨⟨⟨⟨⟨True.intro, row_367, True.intro⟩, row_368, ⟨True.intro, row_369, True.intro⟩⟩, row_370, ⟨⟨True.intro, row_371, True.intro⟩, row_372, True.intro⟩⟩, row_373, ⟨⟨⟨True.intro, row_374, True.intro⟩, row_375, True.intro⟩, row_376, ⟨⟨True.intro, row_377, True.intro⟩, row_378, True.intro⟩⟩⟩, row_379, ⟨⟨⟨⟨True.intro, row_380, True.intro⟩, row_381, ⟨True.intro, row_382, True.intro⟩⟩, row_383, ⟨⟨True.intro, row_384, True.intro⟩, row_385, True.intro⟩⟩, row_386, ⟨⟨⟨True.intro, row_387, True.intro⟩, row_388, True.intro⟩, row_389, ⟨⟨True.intro, row_390, True.intro⟩, row_391, True.intro⟩⟩⟩⟩, row_392, ⟨⟨⟨⟨⟨True.intro, row_393, True.intro⟩, row_394, ⟨True.intro, row_395, True.intro⟩⟩, row_396, ⟨⟨True.intro, row_397, True.intro⟩, row_398, True.intro⟩⟩, row_399, ⟨⟨⟨True.intro, row_400, True.intro⟩, row_401, True.intro⟩, row_402, ⟨⟨True.intro, row_403, True.intro⟩, row_404, True.intro⟩⟩⟩, row_405, ⟨⟨⟨⟨True.intro, row_406, True.intro⟩, row_407, ⟨True.intro, row_408, True.intro⟩⟩, row_409, ⟨⟨True.intro, row_410, True.intro⟩, row_411, True.intro⟩⟩, row_412, ⟨⟨⟨True.intro, row_413, True.intro⟩, row_414, True.intro⟩, row_415, ⟨⟨True.intro, row_416, True.intro⟩, row_417, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem checked_new_widths :
    newRankTree.All (fun w _r => w.length = 6 ∧ w ≠ w.reverse) := by
  decide

private theorem mixedBelow_sound {w : Word} {r : Nat}
    (h : mixedBelow r w = true) :
    ∃ s, mixedLookup w = some s ∧ s < r := by
  unfold mixedBelow at h
  split at h
  · contradiction
  · rename_i s hs
    exact ⟨s,hs,of_decide_eq_true h⟩

private theorem new_rows_closed {p q : Word} {r : Nat}
    (hp : lookup newRankTree p = some r)
    (hq : q ∈ SevenColumn.prefixPredecessors p) :
    ∃ s, mixedLookup q = some s ∧ s < r := by
  have hrow := lookup_all checked_new_rows hp
  exact mixedBelow_sound ((List.all_eq_true.mp hrow) q hq)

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
      nextWidth (columnSum e W) W = L ∧
      (∀ i : Nat, i < L → nextColumns (columnSum e W) W i = columnSum d L i) := by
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
  exact ⟨hW6,hmem,hw,hagree⟩

theorem numeric_time_le_rank (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 6 ≤ L →
      mixedLookup (wordPrefix (columnSum d L) 6) = some r →
      t ≤ r := by
  induction t with
  | zero =>
      intro _d _L r _hd _hL _hr
      exact Nat.zero_le r
  | succ t ih =>
      intro d L r hd hL hr
      cases hold : EarlierSixAncestryCuts.mixedLookup
          (wordPrefix (columnSum d L) 6) with
      | some s =>
          have heq : s = r := Option.some.inj (by
            simpa only [mixedLookup,hold] using hr)
          have htime := EarlierSixAncestryCuts.numeric_time_le_mixed_rank
            n hn (t+1) d L s hd hL hold
          omega
      | none =>
          cases hshared : lookup OldestSixLiftedFork.rankTree
              (wordPrefix (columnSum d L) 6) with
          | some s =>
              have heq : s = r := Option.some.inj (by
                simpa only [mixedLookup,hold,hshared] using hr)
              have htime := OldestSixLiftedFork.numeric_time_le_rank
                n hn (t+1) d L s hd hL hshared
              omega
          | none =>
              have hnew : lookup newRankTree (wordPrefix (columnSum d L) 6) = some r := by
                simpa only [mixedLookup,hold,hshared] using hr
              have haTarget : Admissible L (columnSum d L) :=
                NormalizationBridge.canonical_admissible (orbit n (t+1)) d L hd
              have hstored := lookup_all checked_new_widths hnew
              have hL7 := nonpal_width_seven (columnSum d L) L haTarget hL hstored.2
              obtain ⟨e,W,he⟩ := canonical_exists (orbit n t) (orbit_positive n hn t)
              obtain ⟨hW6,hmem,_hw,_hcols⟩ := canonical_predecessor_six
                (orbit n t) e d W L he hd hL7
              obtain ⟨s,hs,hsr⟩ := new_rows_closed hnew hmem
              have htime : t ≤ s := ih e W s he hW6 hs
              omega

def mixedAtMost (bound : Nat) (w : Word) : Bool :=
  match mixedLookup w with
  | none => false
  | some r => decide (r ≤ bound)

private theorem mixedAtMost_sound (bound : Nat) (w : Word)
    (h : mixedAtMost bound w = true) :
    ∃ r, mixedLookup w = some r ∧ r ≤ bound := by
  unfold mixedAtMost at h
  split at h
  · contradiction
  · rename_i r hr
    exact ⟨r,hr,of_decide_eq_true h⟩

def transitionCases : List (Word × Nat × List Word) := [([18,7,4,5,11,9],0,[[9,3,12,2,5,9],[9,3,12,2,5,14]]),([9,3,12,2,5,9],0,[[4,11,15,10,12,9]]),([4,11,15,10,12,9],1,[[13,7,8,2,9,9]]),([9,3,12,2,5,14],0,[[4,11,15,10,12,6]]),([4,11,15,10,12,6],1,[[13,7,8,2,9,16]]),([18,16,13,5,2,0],0,[[9,8,6,12,10,9]]),([9,8,6,12,10,9],0,[[4,14,2,16,4,9],[4,14,2,16,4,14]]),([4,14,2,16,4,9],0,[[2,7,1,8,2,4]]),([2,7,1,8,2,4],0,[[1,3,10,13,10,11]]),([1,3,10,13,10,11],1,[[10,2,8,5,5,6],[10,2,8,5,5,15],[10,11,8,5,5,6],[10,11,8,5,5,15],[10,11,8,5,14,6],[10,11,8,5,14,15]]),([4,14,2,16,4,14],0,[[2,7,1,8,2,7]]),([2,7,1,8,2,7],0,[[1,3,10,13,10,13]]),([1,3,10,13,10,13],1,[[10,2,8,5,5,8],[10,2,8,5,5,17],[10,11,8,5,5,8],[10,11,8,5,5,17],[10,11,8,5,14,8],[10,11,8,5,14,17]]),([18,16,13,5,11,9],0,[[9,8,6,12,15,4],[9,8,6,12,15,9]]),([9,8,6,12,15,4],0,[[4,14,2,16,7,2]]),([4,14,2,16,7,2],0,[[2,7,1,8,3,11]]),([2,7,1,8,3,11],0,[[1,3,10,13,11,5]]),([1,3,10,13,11,5],1,[[10,2,8,14,15,9],[10,11,8,5,15,9]]),([9,8,6,12,15,9],0,[[4,14,2,16,7,4]]),([4,14,2,16,7,4],0,[[2,7,1,8,3,12]]),([2,7,1,8,3,12],0,[[1,3,10,13,11,5]]),([18,7,4,5,2,18],0,[[9,3,12,2,1,9]]),([9,3,12,2,1,9],0,[[4,11,15,10,10,9]]),([4,11,15,10,10,9],1,[[13,7,8,2,8,1],[13,7,8,2,8,10]]),([18,16,13,5,2,9],0,[[9,8,6,12,10,14]]),([9,8,6,12,10,14],0,[[4,14,2,16,4,17]]),([4,14,2,16,4,17],0,[[2,7,1,8,2,8]]),([2,7,1,8,2,8],0,[[1,3,10,13,10,13]]),([18,16,13,5,11,18],0,[[9,8,6,12,15,8]]),([9,8,6,12,15,8],0,[[4,14,2,16,7,4]]),([18,7,4,5,11,10],0,[[9,3,12,2,5,15]]),([9,3,12,2,5,15],0,[[4,11,15,10,12,7]]),([4,11,15,10,12,7],1,[[13,7,8,2,9,17]]),([18,16,13,5,2,1],0,[[9,8,6,12,10,10]]),([9,8,6,12,10,10],0,[[4,14,2,16,4,15]]),([4,14,2,16,4,15],0,[[2,7,1,8,2,7]]),([18,16,13,5,2,10],0,[[9,8,6,12,10,14]]),([18,16,13,5,11,10],0,[[9,8,6,12,15,4]])]

def checkTransition (item : Word × Nat × List Word) : Bool :=
  decide (item.1.length = 6 ∧ item.1 ≠ item.1.reverse ∧
    ((item.2.1 = 0 ∧
      (10 < item.1[0]! ∨ item.2.2.all (fun w => decide (w[0]! ≤ 8)) = true)) ∨
     (item.2.1 = 1 ∧ item.2.2.all (fun w => decide (10 ≤ w[0]!)) = true)) ∧
    (SevenColumn.prefixPredecessors item.1).all (fun w =>
      decide (mixedAtMost 6 w = true ∨ w ∈ item.2.2)) = true)

theorem checked_transition_rows :
    transitionCases.all checkTransition = true := by
  decide

private theorem transition_spec (p : Word) (g : Nat) (options : List Word)
    (hp : (p,g,options) ∈ transitionCases) :
    p.length = 6 ∧ p ≠ p.reverse ∧
    ((g = 0 ∧ (10 < p[0]! ∨ options.all (fun w => decide (w[0]! ≤ 8)) = true)) ∨
     (g = 1 ∧ options.all (fun w => decide (10 ≤ w[0]!)) = true)) ∧
    (SevenColumn.prefixPredecessors p).all (fun w =>
      decide (mixedAtMost 6 w = true ∨ w ∈ options)) = true := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_transition_rows) (p,g,options) hp)

theorem numeric_predecessor_after_eight
    (n t : Nat) (hn : 0 < n) (ht : 8 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p : Word) (g : Nat) (options : List Word)
    (hp : (p,g,options) ∈ transitionCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 6 ∈ options ∧
      carry (columnSum e W) W = g ∧ L = W+g := by
  obtain ⟨_hp6,hne,hguard,hcover⟩ := transition_spec p g options hp
  have haTarget : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit n t) d L hd
  have hnp : wordPrefix (columnSum d L) 6 ≠
      (wordPrefix (columnSum d L) 6).reverse := by
    simpa only [hcurrent] using hne
  have hL7 := nonpal_width_seven (columnSum d L) L haTarget hL hnp
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  obtain ⟨hW,hmem,hw,hcols⟩ := canonical_predecessor_six
    (orbit n (t-1)) e d W L he hdStep hL7
  rw [hcurrent] at hmem
  have hsource : wordPrefix (columnSum e W) 6 ∈ options := by
    have hcase := of_decide_eq_true
      ((List.all_eq_true.mp hcover) (wordPrefix (columnSum e W) 6) hmem)
    rcases hcase with hcut | hkeep
    · obtain ⟨r,hr,hr6⟩ := mixedAtMost_sound 6
        (wordPrefix (columnSum e W) 6) hcut
      have htime := numeric_time_le_rank n hn (t-1) e W r he hW hr
      omega
    · exact hkeep
  let q : Nat → Nat := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hcurrent0 := congrArg (fun w : Word => w[0]!) hcurrent
  change columnSum d L 0 = p[0]! at hcurrent0
  have hout : nextColumns q W 0 = p[0]! :=
    (hcols 0 (by omega)).trans hcurrent0
  have hcarry : carry q W = g := by
    rcases hguard with ⟨hg,hzeroGuard⟩ | ⟨hg,hbig⟩
    · rw [hg]
      rcases hzeroGuard with hlarge | hsmall
      · have hq := ha.2.2.1 0 ha.1
        have hc := carry_bounded q W ha.2.2.1 W (Nat.le_refl W)
        have hone : carry q 1 = q 0 / 10 := rfl
        by_cases hz : carry q W = 0
        · exact hz
        · have hgrowth : carry q W = 1 := by omega
          have hover := next_column_overflow_outer q W ha.1 hgrowth
          omega
      · have hsmallActual := of_decide_eq_true
          ((List.all_eq_true.mp hsmall) (wordPrefix q 6) hsource)
        change q 0 ≤ 8 at hsmallActual
        exact NormalizationBridge.outer_small_no_overflow q W ha hsmallActual
    · rw [hg]
      have hbigActual := of_decide_eq_true
        ((List.all_eq_true.mp hbig) (wordPrefix q 6) hsource)
      change 10 ≤ q 0 at hbigActual
      exact OverflowNormalizationNine.outer_large_overflow q W ha hbigActual
  have hg01 : g = 0 ∨ g = 1 := by
    rcases hguard with hzero | hone
    · exact Or.inl hzero.1
    · exact Or.inr hone.1
  have hLW : L = W+g := by
    change nextWidth q W = L at hw
    rcases hg01 with hz | ho
    · simpa [nextWidth,hcarry,hz] using hw.symm
    · simpa [nextWidth,hcarry,ho] using hw.symm
  exact ⟨hW,hsource,hcarry,hLW⟩

#print axioms checked_new_rows
#print axioms checked_new_widths
#print axioms numeric_time_le_rank
#print axioms checked_transition_rows
#print axioms numeric_predecessor_after_eight
end P196.Direct196Nongrowth.FocusedTenSixForkCuts
