import P196.PalindromePrefixAncestry.SevenColumn.Prefix217.RankTree
import P196.PalindromePrefixAncestry.SevenColumn.PrefixChecksBase
namespace Agent118.Cert217
open SevenColumn.Certificate Agent118.PrefixKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked_leaf0947 : checkRowsBlock ranks (fastLongPred 7) leaf0947 = true := by decide +kernel
theorem row_branch0947 : checkRow ranks (fastLongPred 7) [2,7,8,2,17,18,2] 1 = true := by decide +kernel
theorem checked_leaf0948 : checkRowsBlock ranks (fastLongPred 7) leaf0948 = true := by decide +kernel
theorem row_branch0948 : checkRow ranks (fastLongPred 7) [2,7,8,2,17,13,13] 4 = true := by decide +kernel
theorem checked_leaf0949 : checkRowsBlock ranks (fastLongPred 7) leaf0949 = true := by decide +kernel
theorem row_branch0949 : checkRow ranks (fastLongPred 7) [2,7,8,3,0,3,12] 17 = true := by decide +kernel
theorem checked_leaf0950 : checkRowsBlock ranks (fastLongPred 7) leaf0950 = true := by decide +kernel
theorem row_branch0950 : checkRow ranks (fastLongPred 7) [2,7,8,3,1,10,14] 17 = true := by decide +kernel
end Agent118.Cert217
