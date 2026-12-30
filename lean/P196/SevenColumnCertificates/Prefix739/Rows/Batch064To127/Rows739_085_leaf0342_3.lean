import P196.SevenColumnCertificates.Prefix739.Rank739
import P196.SevenColumnCertificates.Common.FastRowsBase
namespace SevenColumn.Certificate739
open Certificate
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem row_leaf0342_42 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,3,4] 10 = true := by decide +kernel
theorem row_leaf0342_43 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,3,9] 10 = true := by decide +kernel
theorem row_leaf0342_44 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,3,10] 10 = true := by decide +kernel
theorem row_leaf0342_45 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,3,11] 37 = true := by decide +kernel
theorem row_leaf0342_46 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,3,12] 10 = true := by decide +kernel
theorem row_leaf0342_47 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,3,13] 1 = true := by decide +kernel
theorem row_leaf0342_48 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,3,14] 1 = true := by decide +kernel
theorem row_leaf0342_49 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,4,0] 0 = true := by decide +kernel
theorem row_leaf0342_50 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,4,1] 1 = true := by decide +kernel
theorem row_leaf0342_51 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,4,2] 10 = true := by decide +kernel
theorem row_leaf0342_52 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,4,3] 10 = true := by decide +kernel
theorem row_leaf0342_53 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,4,4] 10 = true := by decide +kernel
theorem row_leaf0342_54 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,4,9] 37 = true := by decide +kernel
theorem row_leaf0342_55 : checkRow ranks (fastLongPred 7) [3,11,14,9,4,4,10] 37 = true := by decide +kernel
end SevenColumn.Certificate739
