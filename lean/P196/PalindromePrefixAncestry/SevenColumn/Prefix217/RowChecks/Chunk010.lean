import P196.PalindromePrefixAncestry.SevenColumn.Prefix217.RankTree
import P196.PalindromePrefixAncestry.SevenColumn.PrefixChecksBase
namespace Agent118.Cert217
open SevenColumn.Certificate Agent118.PrefixKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked_leaf0074 : checkRowsBlock ranks (fastLongPred 7) leaf0074 = true := by decide +kernel
theorem row_branch0074 : checkRow ranks (fastLongPred 7) [1,0,13,10,11,10,1] 0 = true := by decide +kernel
theorem checked_leaf0075 : checkRowsBlock ranks (fastLongPred 7) leaf0075 = true := by decide +kernel
theorem row_branch0075 : checkRow ranks (fastLongPred 7) [1,0,13,10,11,1,4] 0 = true := by decide +kernel
end Agent118.Cert217
