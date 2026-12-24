import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_06_bool : kindBlockB 48 8=true := by
  decide +kernel

theorem checked_06 : ∀ k : Fin 8, KindChecked (kindAt (48+k.val)) :=
  kindBlockB_sound 48 8 checked_06_bool

#print axioms checked_06
end N76UniformCapPrefixGraph.Six
