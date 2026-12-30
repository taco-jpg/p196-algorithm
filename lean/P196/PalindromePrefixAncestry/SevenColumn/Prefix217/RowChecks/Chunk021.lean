import P196.PalindromePrefixAncestry.SevenColumn.Prefix217.RankTree
import P196.PalindromePrefixAncestry.SevenColumn.PrefixChecksBase
namespace Agent118.Cert217
open SevenColumn.Certificate Agent118.PrefixKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked_leaf0125 : checkRowsBlock ranks (fastLongPred 7) leaf0125 = true := by decide +kernel
theorem row_branch0125 : checkRow ranks (fastLongPred 7) [1,0,13,11,3,13,12] 0 = true := by decide +kernel
theorem checked_leaf0126 : checkRowsBlock ranks (fastLongPred 7) leaf0126 = true := by decide +kernel
theorem row_branch0126 : checkRow ranks (fastLongPred 7) [1,0,13,10,1,12,9] 0 = true := by decide +kernel
theorem checked_leaf0127 : checkRowsBlock ranks (fastLongPred 7) leaf0127 = true := by decide +kernel
theorem row_branch0127 : checkRow ranks (fastLongPred 7) [1,0,13,12,11,12,13] 0 = true := by decide +kernel
theorem checked_leaf0128 : checkRowsBlock ranks (fastLongPred 7) leaf0128 = true := by decide +kernel
theorem row_branch0128 : checkRow ranks (fastLongPred 7) [1,0,13,12,12,11,2] 0 = true := by decide +kernel
theorem checked_leaf0129 : checkRowsBlock ranks (fastLongPred 7) leaf0129 = true := by decide +kernel
theorem row_branch0129 : checkRow ranks (fastLongPred 7) [1,0,13,12,12,2,9] 4 = true := by decide +kernel
end Agent118.Cert217
