import P196.N228RootPrefix17415.Engine

namespace N228RootPrefix17415
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Closed certificate for one new six-cell prefix, with arbitrary suffix carries. -/
theorem sixth17415497_exhausted : layers [[17,4,15,4,9,7]] 23 = [] := by
  decide +kernel

#print axioms sixth17415497_exhausted
end N228RootPrefix17415
