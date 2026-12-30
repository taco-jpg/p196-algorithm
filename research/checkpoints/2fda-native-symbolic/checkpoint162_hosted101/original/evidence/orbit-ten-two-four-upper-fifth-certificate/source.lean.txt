import P196.Actual196SourceNineE8HighFourthCertificate

/-!
The ten displayed rows and six edges are exact selections from the existing
e769 six-column data. No predecessor search or earlier rank census is rerun.
The accepted SixAncestorDead relation supplies the actual-time framework.
The two logical assembly helpers transport equality before inspecting membership;
all finite identities below remain ordinary kernel obligations for this source.
-/
namespace Actual196TenTwoFourUpperFifthCertificate

open SevenColumn Actual196SourceNineE8HighFourthCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem dead_of_empty (p : List Nat)
    (href : BreaksSixReflection p) (hprev : prefixPredecessors p=[]) :
    SixAncestorDead p := by
  refine SixAncestorDead.step href ?_
  intro s hs
  have hnil : s ∈ ([] : List (List Nat)) :=
    Eq.mp (congrArg (fun xs : List (List Nat) => s ∈ xs) hprev) hs
  cases hnil

private theorem dead_of_single (p r : List Nat)
    (href : BreaksSixReflection p) (hprev : prefixPredecessors p=[r])
    (hr : SixAncestorDead r) : SixAncestorDead p := by
  refine SixAncestorDead.step href ?_
  intro s hs
  have hsingle : s ∈ [r] :=
    Eq.mp (congrArg (fun xs : List (List Nat) => s ∈ xs) hprev) hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hsingle
  exact Eq.mpr (congrArg SixAncestorDead hsingle) hr

private theorem leaf_zero : SixAncestorDead [1,5,5,5,7,0] := by
  exact dead_of_empty [1,5,5,5,7,0]
    (by unfold BreaksSixReflection; decide +kernel) (by decide +kernel)

private theorem leaf_one : SixAncestorDead [1,5,5,5,7,1] := by
  exact dead_of_empty [1,5,5,5,7,1]
    (by unfold BreaksSixReflection; decide +kernel) (by decide +kernel)

private theorem third_zero : SixAncestorDead [2,10,10,10,14,1] := by
  exact dead_of_single [2,10,10,10,14,1] [1,5,5,5,7,0]
    (by unfold BreaksSixReflection; decide +kernel) (by decide +kernel) leaf_zero

private theorem third_one : SixAncestorDead [2,10,10,10,14,3] := by
  exact dead_of_single [2,10,10,10,14,3] [1,5,5,5,7,1]
    (by unfold BreaksSixReflection; decide +kernel) (by decide +kernel) leaf_one

private theorem second_zero : SixAncestorDead [5,1,2,2,9,4] := by
  exact dead_of_single [5,1,2,2,9,4] [2,10,10,10,14,1]
    (by unfold BreaksSixReflection; decide +kernel) (by decide +kernel) third_zero

private theorem second_one : SixAncestorDead [5,1,2,2,9,8] := by
  exact dead_of_single [5,1,2,2,9,8] [2,10,10,10,14,3]
    (by unfold BreaksSixReflection; decide +kernel) (by decide +kernel) third_one

private theorem root_zero_zero : SixAncestorDead [10,2,4,4,18,8] := by
  exact dead_of_single [10,2,4,4,18,8] [5,1,2,2,9,4]
    (by unfold BreaksSixReflection; decide +kernel) (by decide +kernel) second_zero

private theorem root_zero_one : SixAncestorDead [10,2,4,4,18,17] := by
  exact dead_of_single [10,2,4,4,18,17] [5,1,2,2,9,8]
    (by unfold BreaksSixReflection; decide +kernel) (by decide +kernel) second_one

private theorem root_one_zero : SixAncestorDead [10,2,4,13,18,8] := by
  exact dead_of_empty [10,2,4,13,18,8]
    (by unfold BreaksSixReflection; decide +kernel) (by decide +kernel)

private theorem root_one_one : SixAncestorDead [10,2,4,13,18,17] := by
  exact dead_of_empty [10,2,4,13,18,17]
    (by unfold BreaksSixReflection; decide +kernel) (by decide +kernel)

theorem ten_two_four_upper_fifth_dead
    (c e : Nat) (hc : c<2) (he : e<2) :
    SixAncestorDead [10,2,4,4+9*c,18,8+9*e] := by
  have hcCases : c=0 ∨ c=1 := by omega
  have heCases : e=0 ∨ e=1 := by omega
  rcases hcCases with rfl | rfl
  · rcases heCases with rfl | rfl
    · exact root_zero_zero
    · exact root_zero_one
  · rcases heCases with rfl | rfl
    · exact root_one_zero
    · exact root_one_one

#print axioms ten_two_four_upper_fifth_dead

end Actual196TenTwoFourUpperFifthCertificate
