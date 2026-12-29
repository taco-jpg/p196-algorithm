import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightEarlyOddCarryAnnotatedPredecessors

/-! The actual Q5 join for locally certified saved annotated DAG coverage.
The complete annotated parent is returned first. A certificate retains the
whole source prefix together with both residual endpoint carries.
A finite input-family membership is an explicit certificate obligation;
this module does not assert that a computational input list is exhaustive.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open EarlyOddCarryAnnotatedPredecessors
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiveAnnotatedFiniteCoverage

def phaseFiveEndpoint (Q : Nat → List Nat) (n : Nat) : EndpointRow :=
  ((Q 5).take n,exitCarry ((Q 5).drop n).reverse 1,
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop n).reverse 0)

theorem phase5_saved_endpoint_coverage
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseFiveAnnotatedTerminalPrefix Q B n)
    (output : List EndpointRow)
    (hcover : FilteredEndpointCoverage ((Q 7).take n) [] 1 0 1 1 output) :
    PhaseFiveAnnotatedTerminalPrefix Q B n ∧
      phaseFiveEndpoint Q n∈output := by
  refine ⟨hParent,?_⟩
  exact filtered_endpoint_mem ((Q 7).take n) [] 1 0 1 1 output hcover
    (phaseFiveEndpoint Q n) hParent.2.2.2.2.2.1

theorem phase5_saved_family_coverage
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseFiveAnnotatedTerminalPrefix Q B n)
    (table : List (List Nat × List EndpointRow))
    (hTarget : ∃ output, ((Q 7).take n,output)∈table)
    (hTable : ∀ entry, entry∈table →
      FilteredEndpointCoverage entry.1 [] 1 0 1 1 entry.2) :
    PhaseFiveAnnotatedTerminalPrefix Q B n ∧
      ∃ output, ((Q 7).take n,output)∈table ∧
        phaseFiveEndpoint Q n∈output := by
  obtain ⟨output,hentry⟩ := hTarget
  have hcover := hTable ((Q 7).take n,output) hentry
  have hrow := (phase5_saved_endpoint_coverage Q B n hParent output hcover).2
  exact ⟨hParent,output,hentry,hrow⟩

theorem phase5_saved_empty_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseFiveAnnotatedTerminalPrefix Q B n)
    (hcover : FilteredEndpointCoverage ((Q 7).take n) [] 1 0 1 1 []) :
    False := by
  have hrow := (phase5_saved_endpoint_coverage Q B n hParent [] hcover).2
  cases hrow

end PhaseFiveAnnotatedFiniteCoverage
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFiveAnnotatedFiniteCoverage.phase5_saved_endpoint_coverage
#print axioms UniformCapLeftTailDynamics.PhaseFiveAnnotatedFiniteCoverage.phase5_saved_family_coverage
#print axioms UniformCapLeftTailDynamics.PhaseFiveAnnotatedFiniteCoverage.phase5_saved_empty_impossible
