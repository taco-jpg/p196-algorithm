import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem phase_block_01 : phaseBlockB 19 19=true := by
  decide +kernel

#print axioms phase_block_01
end N76UniformCapPrefixGraph.Six
