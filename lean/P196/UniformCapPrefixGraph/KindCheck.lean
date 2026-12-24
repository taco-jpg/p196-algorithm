import P196.UniformCapPrefixGraph.Phase00
import P196.UniformCapPrefixGraph.Phase01
import P196.UniformCapPrefixGraph.Phase02
import P196.UniformCapPrefixGraph.Phase03
import P196.UniformCapPrefixGraph.Phase04
import P196.UniformCapPrefixGraph.Phase05
import P196.UniformCapPrefixGraph.Phase06
import P196.UniformCapPrefixGraph.Phase07
import P196.UniformCapPrefixGraph.Phase08
import P196.UniformCapPrefixGraph.Phase09
import P196.UniformCapPrefixGraph.Phase10
import P196.UniformCapPrefixGraph.Phase11

namespace N76UniformCapPrefixGraph
namespace Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem phase_checked (r : Fin 2) (t : Fin 228) : PhaseChecked r t := by
  have ht := t.isLt
  by_cases h0 : t.val<19
  · exact phaseBlockB_sound 0 19 phase_block_00 r t (by omega) (by omega)
  by_cases h1 : t.val<38
  · exact phaseBlockB_sound 19 19 phase_block_01 r t (by omega) (by omega)
  by_cases h2 : t.val<57
  · exact phaseBlockB_sound 38 19 phase_block_02 r t (by omega) (by omega)
  by_cases h3 : t.val<76
  · exact phaseBlockB_sound 57 19 phase_block_03 r t (by omega) (by omega)
  by_cases h4 : t.val<95
  · exact phaseBlockB_sound 76 19 phase_block_04 r t (by omega) (by omega)
  by_cases h5 : t.val<114
  · exact phaseBlockB_sound 95 19 phase_block_05 r t (by omega) (by omega)
  by_cases h6 : t.val<133
  · exact phaseBlockB_sound 114 19 phase_block_06 r t (by omega) (by omega)
  by_cases h7 : t.val<152
  · exact phaseBlockB_sound 133 19 phase_block_07 r t (by omega) (by omega)
  by_cases h8 : t.val<171
  · exact phaseBlockB_sound 152 19 phase_block_08 r t (by omega) (by omega)
  by_cases h9 : t.val<190
  · exact phaseBlockB_sound 171 19 phase_block_09 r t (by omega) (by omega)
  by_cases h10 : t.val<209
  · exact phaseBlockB_sound 190 19 phase_block_10 r t (by omega) (by omega)
  exact phaseBlockB_sound 209 19 phase_block_11 r t (by omega) (by omega)

theorem kind_index_lt : ∀ (r : Fin 2) (t : Fin 228), kindIndex r t<175 := by
  intro r t
  exact (phase_checked r t).1

/-- Compression preserves every original phase, alignment, crop and incident row. -/
theorem kind_descriptor : ∀ (r : Fin 2) (t : Fin 228),
    kindAt (kindIndex r t)=
      ⟨value r t,high t,moving t,rowIndex r t,rowIndex r (cycNext 228 (by decide) t)⟩ := by
  intro r t
  exact (phase_checked r t).2

theorem rank_checked_of_kinds (r : Fin 2)
    (hk : ∀ k : Fin 175, KindChecked (kindAt k.val)) :
    RankChecked 228 (by decide) high moving (value r) (rank r) (incoming r) := by
  intro t a b e beta
  have hc := hk ⟨kindIndex r t,kind_index_lt r t⟩
  change KindChecked (kindAt (kindIndex r t)) at hc
  rw [kind_descriptor r t] at hc
  exact hc a b e beta

#print axioms kindCheckB_sound
#print axioms kind_descriptor
#print axioms rank_checked_of_kinds
end Six
end N76UniformCapPrefixGraph
