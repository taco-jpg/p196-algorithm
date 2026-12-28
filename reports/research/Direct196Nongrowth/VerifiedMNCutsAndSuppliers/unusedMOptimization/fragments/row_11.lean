private theorem row_11 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,7,7,13,6] 0 = true := by
  exact rank_zero_row_copy
    FirstJSixColumnLowTailCertificate.rankTree rankTree [1,18,7,7,13,6]
    FirstJSixColumnLowTailCertificate.checked_rows (by decide +kernel)
