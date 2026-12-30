import P196.Actual196SourceNineE8HighFourthCertificate
import P196.Actual196SourceNineE8LowFourthCertificateChunk00
import P196.Actual196SourceNineE8LowFourthCertificateChunk01

/-!
Source-only partition of the original low-fourth certificate.
This chunk retains original rows dead064 through dead095.
Every row proof body and both original kernel decisions are unchanged.
Only row lemmas needed by another chunk are exposed as technical reuse.
The original native080 failure remains separate; this source has no native entry.
-/
namespace Actual196SourceNineE8LowFourthCertificate

open SevenColumn
open Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem dead064 : SixAncestorDead [6,0,6,9,18,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,2] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead065 : SixAncestorDead [6,0,6,14,17,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,12] = [[3,0,3,7,8,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead028

theorem dead066 : SixAncestorDead [6,0,6,9,18,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,6] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead067 : SixAncestorDead [6,0,6,14,17,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,16] = [[3,0,3,7,8,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead029

theorem dead068 : SixAncestorDead [6,4,16,9,13,2] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,2] = [[3,2,8,4,16,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead030

theorem dead069 : SixAncestorDead [6,4,16,9,13,6] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,6] = [[3,2,8,4,16,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead031

theorem dead070 : SixAncestorDead [6,4,16,9,17,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,12] = [[3,2,8,4,18,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead032

theorem dead071 : SixAncestorDead [6,4,16,9,17,16] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,16] = [[3,2,8,4,18,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead033

theorem dead072 : SixAncestorDead [6,4,16,14,7,12] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,12] = [[3,2,8,7,3,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead034

theorem dead073 : SixAncestorDead [6,4,16,14,7,17] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,17] = [[3,2,8,7,3,18]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead035

theorem dead074 : SixAncestorDead [6,0,2,0,3,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,11] = [[3,0,1,0,1,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead036

theorem dead075 : SixAncestorDead [6,0,2,0,3,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,15] = [[3,0,1,0,1,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead037

theorem dead076 : SixAncestorDead [6,0,2,0,8,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,1] = [[3,0,1,0,4,0]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead038

theorem dead077 : SixAncestorDead [6,0,2,0,8,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,5] = [[3,0,1,0,4,2]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead039

theorem dead078 : SixAncestorDead [6,0,6,10,3,1] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,1] = [[3,0,3,5,1,10]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead040

theorem dead079 : SixAncestorDead [6,0,6,10,3,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,3,5] = [[3,0,3,5,1,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead041

theorem dead080 : SixAncestorDead [6,0,6,10,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,11] = [[3,0,3,5,3,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead042

theorem dead081 : SixAncestorDead [6,0,6,10,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,10,7,15] = [[3,0,3,5,3,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead043

theorem dead082 : SixAncestorDead [6,0,6,9,18,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,0] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead083 : SixAncestorDead [6,0,6,14,17,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,10] = [[3,0,3,7,8,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead044

theorem dead084 : SixAncestorDead [6,0,6,9,18,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,9,18,5] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead085 : SixAncestorDead [6,0,6,14,17,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,6,14,17,15] = [[3,0,3,7,8,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead045

theorem dead086 : SixAncestorDead [6,4,16,9,13,0] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,0] = [[3,2,8,4,16,9]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead046

theorem dead087 : SixAncestorDead [6,4,16,9,13,5] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,13,5] = [[3,2,8,4,16,12]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead031

theorem dead088 : SixAncestorDead [6,4,16,9,17,10] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,10] = [[3,2,8,4,18,14]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead047

theorem dead089 : SixAncestorDead [6,4,16,9,17,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,9,17,15] = [[3,2,8,4,18,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead033

theorem dead090 : SixAncestorDead [6,4,16,14,7,11] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,11] = [[3,2,8,7,3,15]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead048

theorem dead091 : SixAncestorDead [6,4,16,14,7,15] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,4,16,14,7,15] = [[3,2,8,7,3,17]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead049

theorem dead092 : SixAncestorDead [6,0,2,0,3,13] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,13] = [[3,0,1,0,1,16]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead020

theorem dead093 : SixAncestorDead [6,0,2,0,3,18] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,3,18] = [] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.not_mem_nil] at hs

theorem dead094 : SixAncestorDead [6,0,2,0,8,3] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,3] = [[3,0,1,0,4,1]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead022

theorem dead095 : SixAncestorDead [6,0,2,0,8,8] := by
  apply SixAncestorDead.step
  · unfold BreaksSixReflection
    decide +kernel
  · intro s hs
    have htable : prefixPredecessors [6,0,2,0,8,8] = [[3,0,1,0,4,4]] := by
      decide +kernel
    rw [htable] at hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    subst s
    exact dead050

def lowFourthChunk02Rows : List (List Nat) := [
  [6,0,6,9,18,2],
  [6,0,6,14,17,12],
  [6,0,6,9,18,6],
  [6,0,6,14,17,16],
  [6,4,16,9,13,2],
  [6,4,16,9,13,6],
  [6,4,16,9,17,12],
  [6,4,16,9,17,16],
  [6,4,16,14,7,12],
  [6,4,16,14,7,17],
  [6,0,2,0,3,11],
  [6,0,2,0,3,15],
  [6,0,2,0,8,1],
  [6,0,2,0,8,5],
  [6,0,6,10,3,1],
  [6,0,6,10,3,5],
  [6,0,6,10,7,11],
  [6,0,6,10,7,15],
  [6,0,6,9,18,0],
  [6,0,6,14,17,10],
  [6,0,6,9,18,5],
  [6,0,6,14,17,15],
  [6,4,16,9,13,0],
  [6,4,16,9,13,5],
  [6,4,16,9,17,10],
  [6,4,16,9,17,15],
  [6,4,16,14,7,11],
  [6,4,16,14,7,15],
  [6,0,2,0,3,13],
  [6,0,2,0,3,18],
  [6,0,2,0,8,3],
  [6,0,2,0,8,8]
]

theorem low_fourth_chunk02_graph_dead :
    ∀ p : List Nat, p ∈ lowFourthChunk02Rows → SixAncestorDead p := by
  intro p hp
  simp only [lowFourthChunk02Rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dead064
  · exact dead065
  · exact dead066
  · exact dead067
  · exact dead068
  · exact dead069
  · exact dead070
  · exact dead071
  · exact dead072
  · exact dead073
  · exact dead074
  · exact dead075
  · exact dead076
  · exact dead077
  · exact dead078
  · exact dead079
  · exact dead080
  · exact dead081
  · exact dead082
  · exact dead083
  · exact dead084
  · exact dead085
  · exact dead086
  · exact dead087
  · exact dead088
  · exact dead089
  · exact dead090
  · exact dead091
  · exact dead092
  · exact dead093
  · exact dead094
  · exact dead095

#print axioms dead064
#print axioms dead065
#print axioms dead066
#print axioms dead067
#print axioms dead068
#print axioms dead069
#print axioms dead070
#print axioms dead071
#print axioms dead072
#print axioms dead073
#print axioms dead074
#print axioms dead075
#print axioms dead076
#print axioms dead077
#print axioms dead078
#print axioms dead079
#print axioms dead080
#print axioms dead081
#print axioms dead082
#print axioms dead083
#print axioms dead084
#print axioms dead085
#print axioms dead086
#print axioms dead087
#print axioms dead088
#print axioms dead089
#print axioms dead090
#print axioms dead091
#print axioms dead092
#print axioms dead093
#print axioms dead094
#print axioms dead095
#print axioms low_fourth_chunk02_graph_dead

end Actual196SourceNineE8LowFourthCertificate
