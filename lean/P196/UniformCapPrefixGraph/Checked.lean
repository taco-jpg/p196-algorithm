import P196.UniformCapPrefixGraph.KindCheck
import P196.UniformCapPrefixGraph.Check00
import P196.UniformCapPrefixGraph.Check01
import P196.UniformCapPrefixGraph.Check02
import P196.UniformCapPrefixGraph.Check03
import P196.UniformCapPrefixGraph.Check04
import P196.UniformCapPrefixGraph.Check05
import P196.UniformCapPrefixGraph.Check06
import P196.UniformCapPrefixGraph.Check07
import P196.UniformCapPrefixGraph.Check08
import P196.UniformCapPrefixGraph.Check09
import P196.UniformCapPrefixGraph.Check10
import P196.UniformCapPrefixGraph.Check11
import P196.UniformCapPrefixGraph.Check12
import P196.UniformCapPrefixGraph.Check13
import P196.UniformCapPrefixGraph.Check14
import P196.UniformCapPrefixGraph.Check15
import P196.UniformCapPrefixGraph.Check16
import P196.UniformCapPrefixGraph.Check17
import P196.UniformCapPrefixGraph.Check18
import P196.UniformCapPrefixGraph.Check19
import P196.UniformCapPrefixGraph.Check20
import P196.UniformCapPrefixGraph.Check21

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem all_kinds_checked (k : Fin 175) : KindChecked (kindAt k.val) := by
  have hk := k.isLt
  by_cases h0 : k.val<8
  · have hc := checked_00 ⟨k.val-0,by omega⟩
    simpa only [show 0+(k.val-0)=k.val by omega] using hc
  by_cases h1 : k.val<16
  · have hc := checked_01 ⟨k.val-8,by omega⟩
    simpa only [show 8+(k.val-8)=k.val by omega] using hc
  by_cases h2 : k.val<24
  · have hc := checked_02 ⟨k.val-16,by omega⟩
    simpa only [show 16+(k.val-16)=k.val by omega] using hc
  by_cases h3 : k.val<32
  · have hc := checked_03 ⟨k.val-24,by omega⟩
    simpa only [show 24+(k.val-24)=k.val by omega] using hc
  by_cases h4 : k.val<40
  · have hc := checked_04 ⟨k.val-32,by omega⟩
    simpa only [show 32+(k.val-32)=k.val by omega] using hc
  by_cases h5 : k.val<48
  · have hc := checked_05 ⟨k.val-40,by omega⟩
    simpa only [show 40+(k.val-40)=k.val by omega] using hc
  by_cases h6 : k.val<56
  · have hc := checked_06 ⟨k.val-48,by omega⟩
    simpa only [show 48+(k.val-48)=k.val by omega] using hc
  by_cases h7 : k.val<64
  · have hc := checked_07 ⟨k.val-56,by omega⟩
    simpa only [show 56+(k.val-56)=k.val by omega] using hc
  by_cases h8 : k.val<72
  · have hc := checked_08 ⟨k.val-64,by omega⟩
    simpa only [show 64+(k.val-64)=k.val by omega] using hc
  by_cases h9 : k.val<80
  · have hc := checked_09 ⟨k.val-72,by omega⟩
    simpa only [show 72+(k.val-72)=k.val by omega] using hc
  by_cases h10 : k.val<88
  · have hc := checked_10 ⟨k.val-80,by omega⟩
    simpa only [show 80+(k.val-80)=k.val by omega] using hc
  by_cases h11 : k.val<96
  · have hc := checked_11 ⟨k.val-88,by omega⟩
    simpa only [show 88+(k.val-88)=k.val by omega] using hc
  by_cases h12 : k.val<104
  · have hc := checked_12 ⟨k.val-96,by omega⟩
    simpa only [show 96+(k.val-96)=k.val by omega] using hc
  by_cases h13 : k.val<112
  · have hc := checked_13 ⟨k.val-104,by omega⟩
    simpa only [show 104+(k.val-104)=k.val by omega] using hc
  by_cases h14 : k.val<120
  · have hc := checked_14 ⟨k.val-112,by omega⟩
    simpa only [show 112+(k.val-112)=k.val by omega] using hc
  by_cases h15 : k.val<128
  · have hc := checked_15 ⟨k.val-120,by omega⟩
    simpa only [show 120+(k.val-120)=k.val by omega] using hc
  by_cases h16 : k.val<136
  · have hc := checked_16 ⟨k.val-128,by omega⟩
    simpa only [show 128+(k.val-128)=k.val by omega] using hc
  by_cases h17 : k.val<144
  · have hc := checked_17 ⟨k.val-136,by omega⟩
    simpa only [show 136+(k.val-136)=k.val by omega] using hc
  by_cases h18 : k.val<152
  · have hc := checked_18 ⟨k.val-144,by omega⟩
    simpa only [show 144+(k.val-144)=k.val by omega] using hc
  by_cases h19 : k.val<160
  · have hc := checked_19 ⟨k.val-152,by omega⟩
    simpa only [show 152+(k.val-152)=k.val by omega] using hc
  by_cases h20 : k.val<168
  · have hc := checked_20 ⟨k.val-160,by omega⟩
    simpa only [show 160+(k.val-160)=k.val by omega] using hc
  have hc := checked_21 ⟨k.val-168,by omega⟩
  simpa only [show 168+(k.val-168)=k.val by omega] using hc

theorem six_rank_checked (r : Fin 2) :
    RankChecked 228 (by decide) high moving (value r) (rank r) (incoming r) :=
  rank_checked_of_kinds r all_kinds_checked

/-- Every returning prefix path lies in the certified survivor relation.
The retained states are necessary conditions, not accepted complete caps. -/
theorem six_orbit_pairs (r : Fin 2) (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) high moving (value r) A B) :
    ∀ t, rank r t (A t) (B t)=0 :=
  prefix_orbit_rank_zero 228 (by decide) high moving (value r)
    (rank r) (incoming r) (six_rank_checked r) A B h

#print axioms six_rank_checked
#print axioms six_orbit_pairs
end N76UniformCapPrefixGraph.Six
