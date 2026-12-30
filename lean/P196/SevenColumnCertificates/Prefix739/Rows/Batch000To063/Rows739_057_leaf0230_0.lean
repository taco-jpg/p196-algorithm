import P196.SevenColumnCertificates.Prefix739.Rank739
import P196.SevenColumnCertificates.Common.FastRowsBase
namespace SevenColumn.Certificate739
open Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem row_leaf0230_0 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,12,18] 7 = true := by decide +kernel
theorem row_leaf0230_1 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,0] 7 = true := by decide +kernel
theorem row_leaf0230_2 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,1] 7 = true := by decide +kernel
theorem row_leaf0230_3 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,2] 7 = true := by decide +kernel
theorem row_leaf0230_4 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,3] 7 = true := by decide +kernel
theorem row_leaf0230_5 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,9] 7 = true := by decide +kernel
theorem row_leaf0230_6 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,10] 1 = true := by decide +kernel
theorem row_leaf0230_7 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,11] 1 = true := by decide +kernel
theorem row_leaf0230_8 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,12] 1 = true := by decide +kernel
theorem row_leaf0230_9 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,13] 1 = true := by decide +kernel
theorem row_leaf0230_10 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,14] 1 = true := by decide +kernel
theorem row_leaf0230_11 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,15] 1 = true := by decide +kernel
theorem row_leaf0230_12 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,16] 1 = true := by decide +kernel
theorem row_leaf0230_13 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,14,17] 1 = true := by decide +kernel
end SevenColumn.Certificate739
