import P196.PalindromePrefixAncestry.SevenColumn.Prefix217.RankTree
import P196.PalindromePrefixAncestry.SevenColumn.PrefixChecksBase
namespace Agent118.Cert217
open SevenColumn.Certificate Agent118.PrefixKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked_leaf2918 : checkRowsBlock ranks (fastLongPred 7) leaf2918 = true := by decide +kernel
theorem row_branch2918 : checkRow ranks (fastLongPred 7) [10,9,3,15,4,8,11] 3 = true := by decide +kernel
theorem checked_leaf2919 : checkRowsBlock ranks (fastLongPred 7) leaf2919 = true := by decide +kernel
theorem row_branch2919 : checkRow ranks (fastLongPred 7) [10,9,3,15,4,0,11] 3 = true := by decide +kernel
theorem checked_leaf2920 : checkRowsBlock ranks (fastLongPred 7) leaf2920 = true := by decide +kernel
theorem row_branch2920 : checkRow ranks (fastLongPred 7) [10,9,3,15,3,6,17] 3 = true := by decide +kernel
end Agent118.Cert217
