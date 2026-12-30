import P196.PalindromePrefixAncestry.SevenColumn.Prefix217.RankTree
import P196.PalindromePrefixAncestry.SevenColumn.PrefixChecksBase
namespace Agent118.Cert217
open SevenColumn.Certificate Agent118.PrefixKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_leaf2921_41 : checkRow ranks (fastLongPred 7) [10,9,3,11,10,17,6] 3 = true := by decide +kernel
theorem row_leaf2921_42 : checkRow ranks (fastLongPred 7) [10,9,3,11,10,17,10] 3 = true := by decide +kernel
theorem row_leaf2921_43 : checkRow ranks (fastLongPred 7) [10,9,3,11,10,17,15] 3 = true := by decide +kernel
end Agent118.Cert217
