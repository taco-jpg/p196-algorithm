import P196.Prefixes.Decimal196.Prefix217.Rank.Tree
import P196.Prefixes.Framework.SevenColumnCheckAssembly
namespace Agent118.Cert217
open SevenColumn.Certificate Agent118.PrefixKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem row_leaf1950_42 : checkRow ranks (fastLongPred 7) [5,12,15,14,7,3,7] 13 = true := by decide +kernel
theorem row_leaf1950_43 : checkRow ranks (fastLongPred 7) [5,12,15,14,7,3,8] 13 = true := by decide +kernel
theorem row_leaf1950_44 : checkRow ranks (fastLongPred 7) [5,12,15,14,7,3,10] 13 = true := by decide +kernel
end Agent118.Cert217
