import P196.SevenColumnCertificates.Prefix739.Rank739
import P196.SevenColumnCertificates.Common.FastRowsBase
namespace SevenColumn.Certificate739
open Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem row_leaf0340_0 : checkRow ranks (fastLongPred 7) [3,11,14,9,2,14,12] 10 = true := by decide +kernel
theorem row_leaf0340_1 : checkRow ranks (fastLongPred 7) [3,11,14,9,2,14,13] 10 = true := by decide +kernel
theorem row_leaf0340_2 : checkRow ranks (fastLongPred 7) [3,11,14,9,2,14,14] 10 = true := by decide +kernel
theorem row_leaf0340_3 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,0] 10 = true := by decide +kernel
theorem row_leaf0340_4 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,1] 10 = true := by decide +kernel
theorem row_leaf0340_5 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,2] 10 = true := by decide +kernel
theorem row_leaf0340_6 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,3] 10 = true := by decide +kernel
theorem row_leaf0340_7 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,4] 10 = true := by decide +kernel
theorem row_leaf0340_8 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,9] 10 = true := by decide +kernel
theorem row_leaf0340_9 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,10] 10 = true := by decide +kernel
theorem row_leaf0340_10 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,11] 1 = true := by decide +kernel
theorem row_leaf0340_11 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,12] 1 = true := by decide +kernel
theorem row_leaf0340_12 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,13] 1 = true := by decide +kernel
theorem row_leaf0340_13 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,0,14] 1 = true := by decide +kernel
end SevenColumn.Certificate739
