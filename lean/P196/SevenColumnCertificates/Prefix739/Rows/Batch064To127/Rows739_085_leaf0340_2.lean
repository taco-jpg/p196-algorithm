import P196.SevenColumnCertificates.Prefix739.Rank739
import P196.SevenColumnCertificates.Common.FastRowsBase
namespace SevenColumn.Certificate739
open Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem row_leaf0340_28 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,2,3] 10 = true := by decide +kernel
theorem row_leaf0340_29 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,2,4] 10 = true := by decide +kernel
theorem row_leaf0340_30 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,2,9] 10 = true := by decide +kernel
theorem row_leaf0340_31 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,2,10] 10 = true := by decide +kernel
theorem row_leaf0340_32 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,2,11] 10 = true := by decide +kernel
theorem row_leaf0340_33 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,2,12] 4 = true := by decide +kernel
theorem row_leaf0340_34 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,2,13] 1 = true := by decide +kernel
theorem row_leaf0340_35 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,2,14] 1 = true := by decide +kernel
theorem row_leaf0340_36 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,3,0] 1 = true := by decide +kernel
theorem row_leaf0340_37 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,3,1] 1 = true := by decide +kernel
theorem row_leaf0340_38 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,3,2] 10 = true := by decide +kernel
theorem row_leaf0340_39 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,3,3] 10 = true := by decide +kernel
theorem row_leaf0340_40 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,3,4] 10 = true := by decide +kernel
theorem row_leaf0340_41 : checkRow ranks (fastLongPred 7) [3,11,14,9,3,3,9] 10 = true := by decide +kernel
end SevenColumn.Certificate739
