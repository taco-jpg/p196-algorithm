import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedPrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExactReversePrefixBounds

/-! Local certificates for saved carry-annotated inverse DAGs.
A local transition list contains only one cell's finite choices.
Child coverage is supplied separately; no recursive inverse is evaluated
by a local transition certificate. The full endpoint row is retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open PhaseFourteenThirtySmallOnePrefixInverse
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace CarryAnnotatedDAGCoverage

abbrev PrefixTransition := Nat × Nat × Nat

def annotatedCell (a l b : Nat) : Nat :=
  (a+l)%10+(a+b)%10

def prefixPortTransitions
    (y : Nat) (seed : List Nat) (l i r s p : Nat) :
    List PrefixTransition :=
  (seedHeads seed).flatMap fun a =>
    ([0,1] : List Nat).flatMap fun b =>
      ([0,1] : List Nat).flatMap fun c =>
        if (a+b)/10=r ∧ (annotatedCell a l b+c)/10=s ∧
            (annotatedCell a l b+i)%10+p=y then
          [(a,b,c)]
        else []

abbrev PrefixPortCover
    (ys seed : List Nat) (l i r s p : Nat)
    (P : EndpointRow → Prop) : Prop :=
  ∀ row, row∈prefixPreimagesWithPorts ys seed l i r s p → P row

abbrev PrefixTransitionCover
    (ys seed : List Nat) (l i : Nat)
    (P : EndpointRow → Prop) (edge : PrefixTransition) : Prop :=
  PrefixPortCover ys seed.tail ((edge.1+l)/10)
    ((annotatedCell edge.1 l edge.2.1+i)/10)
    edge.2.1 edge.2.2 ((annotatedCell edge.1 l edge.2.1+edge.2.2)%10)
    (fun row => P (prependEndpoint edge.1 row))

abbrev FilteredEndpointCoverage
    (ys seed : List Nat) (l r p b : Nat)
    (output : List EndpointRow) : Prop :=
  ∀ row, row∈invWithPorts ys seed l r p →
    terminal16ExactPrefixPossible row.1 b row.2.1=true →
    row∈output

theorem prefix_transition_mem
    (y : Nat) (seed : List Nat) (l i r s p a b c : Nat)
    (ha : a∈seedHeads seed) (hb : b∈([0,1] : List Nat))
    (hc : c∈([0,1] : List Nat))
    (hguard : (a+b)/10=r ∧ (annotatedCell a l b+c)/10=s ∧
      (annotatedCell a l b+i)%10+p=y) :
    (a,b,c)∈prefixPortTransitions y seed l i r s p := by
  unfold prefixPortTransitions
  refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
  refine List.mem_flatMap.mpr ⟨b,hb,?_⟩
  refine List.mem_flatMap.mpr ⟨c,hc,?_⟩
  rw [if_pos hguard]
  exact List.mem_cons.mpr (Or.inl rfl)

theorem prefix_nil_cover
    (seed : List Nat) (l i r s p : Nat) (P : EndpointRow → Prop)
    (h : P ([],r,s)) :
    PrefixPortCover [] seed l i r s p P := by
  intro row hrow
  change row∈[([],r,s)] at hrow
  rcases List.mem_cons.mp hrow with heq | hempty
  · exact Eq.mpr (congrArg P heq) h
  · cases hempty

theorem prefix_cons_cover
    (y : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (P : EndpointRow → Prop)
    (hchildren : ∀ edge, edge∈prefixPortTransitions y seed l i r s p →
      PrefixTransitionCover ys seed l i P edge) :
    PrefixPortCover (y::ys) seed l i r s p P := by
  intro row hrow
  simp only [prefixPreimagesWithPorts] at hrow
  rcases List.mem_flatMap.mp hrow with ⟨a,ha,hrow⟩
  rcases List.mem_flatMap.mp hrow with ⟨b,hb,hrow⟩
  rcases List.mem_flatMap.mp hrow with ⟨c,hc,hrow⟩
  change row∈(if (a+b)/10=r ∧ (annotatedCell a l b+c)/10=s ∧
      (annotatedCell a l b+i)%10+p=y then
    (prefixPreimagesWithPorts ys seed.tail ((a+l)/10)
      ((annotatedCell a l b+i)/10) b c
      ((annotatedCell a l b+c)%10)).map (prependEndpoint a)
    else []) at hrow
  by_cases hguard : (a+b)/10=r ∧ (annotatedCell a l b+c)/10=s ∧
    (annotatedCell a l b+i)%10+p=y
  · rw [if_pos hguard] at hrow
    rcases List.mem_map.mp hrow with ⟨tail,htail,heq⟩
    have htailP := hchildren (a,b,c)
      (prefix_transition_mem y seed l i r s p a b c ha hb hc hguard)
      tail htail
    exact Eq.mp (congrArg P heq) htailP
  · rw [if_neg hguard] at hrow
    cases hrow

theorem prefix_cons_cover_of_edges
    (y : Nat) (ys seed : List Nat) (l i r s p : Nat)
    (edges : List PrefixTransition) (P : EndpointRow → Prop)
    (hedges : prefixPortTransitions y seed l i r s p=edges)
    (hchildren : ∀ edge, edge∈edges →
      PrefixTransitionCover ys seed l i P edge) :
    PrefixPortCover (y::ys) seed l i r s p P := by
  apply prefix_cons_cover y ys seed l i r s p P
  intro edge hedge
  exact hchildren edge
    (Eq.mp (congrArg (fun es : List PrefixTransition => edge∈es) hedges) hedge)

theorem inv_with_ports_cover
    (ys seed : List Nat) (l r p : Nat) (P : EndpointRow → Prop)
    (hzero : PrefixPortCover ys seed l 0 r 0 p P)
    (hone : PrefixPortCover ys seed l 0 r 1 (p+1) P) :
    ∀ row, row∈invWithPorts ys seed l r p → P row := by
  intro row hrow
  change row∈prefixPreimagesWithPorts ys seed l 0 r 0 p ++
    prefixPreimagesWithPorts ys seed l 0 r 1 (p+1) at hrow
  rcases List.mem_append.mp hrow with hzeroRow | honeRow
  · exact hzero row hzeroRow
  · exact hone row honeRow

theorem filtered_endpoint_mem
    (ys seed : List Nat) (l r p b : Nat) (output : List EndpointRow)
    (hcover : FilteredEndpointCoverage ys seed l r p b output)
    (row : EndpointRow)
    (hrow : row∈(invWithPorts ys seed l r p).filter
      (fun e => terminal16ExactPrefixPossible e.1 b e.2.1)) :
    row∈output := by
  have hparts := List.mem_filter.mp hrow
  exact hcover row hparts.1 hparts.2

theorem filtered_coverage_of_root_covers
    (ys seed : List Nat) (l r p b : Nat) (output : List EndpointRow)
    (hzero : PrefixPortCover ys seed l 0 r 0 p
      (fun row => terminal16ExactPrefixPossible row.1 b row.2.1=true →
        row∈output))
    (hone : PrefixPortCover ys seed l 0 r 1 (p+1)
      (fun row => terminal16ExactPrefixPossible row.1 b row.2.1=true →
        row∈output)) :
    FilteredEndpointCoverage ys seed l r p b output := by
  exact inv_with_ports_cover ys seed l r p
    (fun row => terminal16ExactPrefixPossible row.1 b row.2.1=true →
      row∈output) hzero hone

end CarryAnnotatedDAGCoverage
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.CarryAnnotatedDAGCoverage.prefix_transition_mem
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedDAGCoverage.prefix_nil_cover
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedDAGCoverage.prefix_cons_cover
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedDAGCoverage.prefix_cons_cover_of_edges
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedDAGCoverage.inv_with_ports_cover
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedDAGCoverage.filtered_endpoint_mem
#print axioms UniformCapLeftTailDynamics.CarryAnnotatedDAGCoverage.filtered_coverage_of_root_covers
