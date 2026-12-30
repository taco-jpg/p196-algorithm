import P196.SevenColumnCertificates.Prefix739.Rank739
import P196.SevenColumnCertificates.Common.FastRowsBase
namespace SevenColumn.Certificate739
open Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem row_leaf0229_14 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,9,9] 7 = true := by decide +kernel
theorem row_leaf0229_15 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,9,10] 7 = true := by decide +kernel
theorem row_leaf0229_16 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,9,11] 7 = true := by decide +kernel
theorem row_leaf0229_17 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,9,12] 7 = true := by decide +kernel
theorem row_leaf0229_18 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,9,14] 7 = true := by decide +kernel
theorem row_leaf0229_19 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,9,15] 7 = true := by decide +kernel
theorem row_leaf0229_20 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,9,16] 1 = true := by decide +kernel
theorem row_leaf0229_21 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,9,17] 1 = true := by decide +kernel
theorem row_leaf0229_22 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,9,18] 1 = true := by decide +kernel
theorem row_leaf0229_23 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,10,0] 1 = true := by decide +kernel
theorem row_leaf0229_24 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,10,1] 1 = true := by decide +kernel
theorem row_leaf0229_25 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,10,2] 1 = true := by decide +kernel
theorem row_leaf0229_26 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,10,3] 1 = true := by decide +kernel
theorem row_leaf0229_27 : checkRow ranks (fastLongPred 7) [3,4,6,10,9,10,4] 1 = true := by decide +kernel
end SevenColumn.Certificate739
