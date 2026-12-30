import P196.PalindromePrefixAncestry.SevenColumn.Prefix217.RankTree
import P196.PalindromePrefixAncestry.SevenColumn.PrefixChecksBase
namespace Agent118.Cert217
open SevenColumn.Certificate Agent118.PrefixKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_leaf2179_33 : checkRow ranks (fastLongPred 7) [7,8,4,3,6,7,5] 5 = true := by decide +kernel
theorem row_leaf2179_34 : checkRow ranks (fastLongPred 7) [7,8,4,3,6,7,6] 5 = true := by decide +kernel
theorem row_leaf2179_35 : checkRow ranks (fastLongPred 7) [7,8,4,3,6,7,9] 5 = true := by decide +kernel
theorem row_leaf2179_36 : checkRow ranks (fastLongPred 7) [7,8,4,3,6,7,11] 5 = true := by decide +kernel
theorem row_leaf2179_37 : checkRow ranks (fastLongPred 7) [7,8,4,3,6,7,14] 2 = true := by decide +kernel
theorem row_leaf2179_38 : checkRow ranks (fastLongPred 7) [7,8,4,3,6,7,16] 2 = true := by decide +kernel
theorem row_leaf2179_39 : checkRow ranks (fastLongPred 7) [7,8,4,5,4,0,9] 2 = true := by decide +kernel
theorem row_leaf2179_40 : checkRow ranks (fastLongPred 7) [7,8,4,5,4,0,14] 2 = true := by decide +kernel
theorem row_leaf2179_41 : checkRow ranks (fastLongPred 7) [7,8,4,5,4,0,18] 2 = true := by decide +kernel
theorem row_leaf2179_42 : checkRow ranks (fastLongPred 7) [7,8,4,5,4,1,0] 0 = true := by decide +kernel
theorem row_leaf2179_43 : checkRow ranks (fastLongPred 7) [7,8,4,5,4,1,1] 1 = true := by decide +kernel
end Agent118.Cert217
