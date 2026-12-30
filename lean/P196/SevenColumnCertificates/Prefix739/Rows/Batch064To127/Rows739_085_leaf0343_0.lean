import P196.SevenColumnCertificates.Prefix739.Rank739
import P196.SevenColumnCertificates.Common.FastRowsBase
namespace SevenColumn.Certificate739
open Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem row_leaf0343_0 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,4,12] 37 = true := by decide +kernel
theorem row_leaf0343_1 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,4,13] 37 = true := by decide +kernel
theorem row_leaf0343_2 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,4,14] 1 = true := by decide +kernel
theorem row_leaf0343_3 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,0] 1 = true := by decide +kernel
theorem row_leaf0343_4 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,1] 1 = true := by decide +kernel
theorem row_leaf0343_5 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,2] 1 = true := by decide +kernel
theorem row_leaf0343_6 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,3] 1 = true := by decide +kernel
theorem row_leaf0343_7 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,4] 1 = true := by decide +kernel
theorem row_leaf0343_8 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,9] 1 = true := by decide +kernel
theorem row_leaf0343_9 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,10] 1 = true := by decide +kernel
theorem row_leaf0343_10 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,11] 1 = true := by decide +kernel
theorem row_leaf0343_11 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,12] 1 = true := by decide +kernel
theorem row_leaf0343_12 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,13] 1 = true := by decide +kernel
theorem row_leaf0343_13 : checkRow ranks (fastLongPred 7) [3,11,14,9,9,0,14] 1 = true := by decide +kernel
end SevenColumn.Certificate739
