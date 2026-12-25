import P196.N228RootPrefix17415.Engine

namespace N228RootPrefix17415
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

-- One retained declared seed. This is a fresh closed kernel certificate;
-- no unavailable discovery journal is re-evaluated or used as a premise.
theorem fifth_seed_47_exhausted : layers [[17,4,15,13,14]] 45 = [] := by
  decide +kernel

#print axioms fifth_seed_47_exhausted
end N228RootPrefix17415
