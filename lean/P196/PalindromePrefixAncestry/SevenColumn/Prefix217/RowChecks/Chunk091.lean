import P196.PalindromePrefixAncestry.SevenColumn.Prefix217.RankTree
import P196.PalindromePrefixAncestry.SevenColumn.PrefixChecksBase
namespace Agent118.Cert217
open SevenColumn.Certificate Agent118.PrefixKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked_leaf0938 : checkRowsBlock ranks (fastLongPred 7) leaf0938 = true := by decide +kernel
theorem row_branch0938 : checkRow ranks (fastLongPred 7) [2,7,8,2,10,17,15] 1 = true := by decide +kernel
theorem checked_leaf0939 : checkRowsBlock ranks (fastLongPred 7) leaf0939 = true := by decide +kernel
theorem row_branch0939 : checkRow ranks (fastLongPred 7) [2,7,8,2,14,16,12] 1 = true := by decide +kernel
theorem checked_leaf0940 : checkRowsBlock ranks (fastLongPred 7) leaf0940 = true := by decide +kernel
theorem row_branch0940 : checkRow ranks (fastLongPred 7) [2,7,8,2,15,6,3] 4 = true := by decide +kernel
theorem checked_leaf0941 : checkRowsBlock ranks (fastLongPred 7) leaf0941 = true := by decide +kernel
theorem row_branch0941 : checkRow ranks (fastLongPred 7) [2,7,8,2,15,1,13] 1 = true := by decide +kernel
end Agent118.Cert217
