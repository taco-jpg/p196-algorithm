import P196.PalindromePrefixAncestry.SevenColumn.Prefix217.RankTree
import P196.PalindromePrefixAncestry.SevenColumn.PrefixChecksBase
namespace Agent118.Cert217
open SevenColumn.Certificate Agent118.PrefixKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_leaf1909_39 : checkRow ranks (fastLongPred 7) [5,12,15,9,9,15,12] 15 = true := by decide +kernel
theorem row_leaf1909_40 : checkRow ranks (fastLongPred 7) [5,12,15,9,9,15,13] 15 = true := by decide +kernel
theorem row_leaf1909_41 : checkRow ranks (fastLongPred 7) [5,12,15,9,9,15,17] 15 = true := by decide +kernel
theorem row_leaf1909_42 : checkRow ranks (fastLongPred 7) [5,12,15,9,9,15,18] 2 = true := by decide +kernel
theorem row_leaf1909_43 : checkRow ranks (fastLongPred 7) [5,12,15,9,9,16,0] 2 = true := by decide +kernel
end Agent118.Cert217
