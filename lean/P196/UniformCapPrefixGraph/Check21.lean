import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_21_bool : kindBlockB 168 7=true := by
  decide +kernel

theorem checked_21 : ∀ k : Fin 7, KindChecked (kindAt (168+k.val)) :=
  kindBlockB_sound 168 7 checked_21_bool

#print axioms checked_21
end N76UniformCapPrefixGraph.Six
