import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates

open P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates

example :
  stepCheck cut1 cut2 9 prefixOne = true ∧
  stepCheck cut2 cut3 10 prefixTwo = true ∧
  stepCheck cut3 cut4 9 prefixThree = true ∧
  allStates (contains stableNine) cut4 = true ∧
  stepCheck stableNine stableNine 9 keepAll = true ∧
  stepCheck stableNine afterTail1 4 keepAll = true ∧
  stepCheck afterTail1 afterTail2 17 keepAll = true ∧
  stepCheck afterTail2 afterTail3 16 keepAll = true ∧
  stepCheck afterTail3 afterTail4 5 keepAll = true ∧
  stepCheck afterTail4 afterTail5 9 keepAll = true ∧
  stepCheck afterTail5 afterTail6 13 keepAll = true ∧
  stepCheck afterTail6 StateTree.empty 2 keepCenter = true := by
  exact five_row_residual_finite_certificate

#print axioms five_row_residual_finite_certificate
