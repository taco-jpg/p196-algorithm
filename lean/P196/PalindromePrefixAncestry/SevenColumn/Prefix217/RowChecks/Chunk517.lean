import P196.PalindromePrefixAncestry.SevenColumn.Prefix217.RankTree
import P196.PalindromePrefixAncestry.SevenColumn.PrefixChecksBase
namespace Agent118.Cert217
open SevenColumn.Certificate Agent118.PrefixKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_leaf2905_41 : checkRow ranks (fastLongPred 7) [10,9,3,9,10,0,0] 0 = true := by decide +kernel
theorem row_leaf2905_42 : checkRow ranks (fastLongPred 7) [10,9,3,9,10,0,1] 2 = true := by decide +kernel
theorem row_leaf2905_43 : checkRow ranks (fastLongPred 7) [10,9,3,9,10,0,2] 2 = true := by decide +kernel
end Agent118.Cert217
