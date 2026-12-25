import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness

/-! Shared transition-image projections for the fixed P196 native witness.
One canonical image predicate is attached to the same reset DFA and JointRows.
The complete Rc and output predecessor conjunctions remain in JointRows; only
their actual transition equalities are used to derive the added projections.
This source does not define a numeric encoder or assert CNF equivalence. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The exact image of one DFA letter, shared by both coordinate projections. -/
def imageOfDFA {N : Nat} (M : DFA N) (letter : Nat) (p : Fin N) : Prop :=
  ∃ a : Fin N, M.step a letter = p

/-- Both directions of the image definition. A true image cell must have a
real predecessor state; forward rows include every actual DFA transition. -/
structure ImageDefinitionRows {N : Nat} (M : DFA N)
    (image : Nat → Fin N → Prop) : Prop where
  transition_image : ∀ (letter : Nat) (a p : Fin N),
    M.step a letter = p → image letter p
  image_predecessor : ∀ (letter : Nat) (p : Fin N),
    image letter p → ∃ a : Fin N, M.step a letter = p

/-- Input-coordinate projection over the existing target/input list. -/
def InputImageClause {N : Nat}
    (rc : Nat → Fin N → Fin N → Prop)
    (image : Nat → Fin N → Prop) (target : Nat) (p p' : Fin N) : Prop :=
  ¬ rc target p p' ∨
    ∃ letter, (target, letter) ∈ IncomingProfile.Quotient.Table.targetInputPairs ∧
      image letter p

/-- Output-coordinate projection for an existing output application. -/
def OutputImageClause {N : Nat}
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (image : Nat → Fin N → Prop)
    (sources : List Nat) (out : Nat) (a p' : Fin N) : Prop :=
  ¬ z sources out a p' ∨ image out p'

/-- INIT is excluded from input rows; output rows use the unchanged finite
application list. No new profile, source-group or route assignment is chosen. -/
structure ImageProjectionRows {N : Nat}
    (rc : Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (image : Nat → Fin N → Prop) : Prop where
  input_image : ∀ target, target ≠ RcLeastWitness.profileRep 0 →
    ∀ p p' : Fin N, InputImageClause rc image target p p'
  output_image :
    ∀ application ∈ IncomingProfile.Quotient.Table.applications,
      ∀ a p' : Fin N, OutputImageClause z image application.1 application.2 a p'

/-- The two definition-row directions characterize the canonical image
pointwise, without choosing an unrelated Boolean witness. -/
theorem image_definition_iff {N : Nat} (M : DFA N)
    (image : Nat → Fin N → Prop) :
    ImageDefinitionRows M image ↔
      ∀ letter p, image letter p ↔ imageOfDFA M letter p := by
  constructor
  · intro h letter p
    constructor
    · intro himage
      exact h.image_predecessor letter p himage
    · intro himage
      rcases himage with ⟨a, hstep⟩
      exact h.transition_image letter a p hstep
  · intro h
    refine ⟨?_, ?_⟩
    · intro letter a p hstep
      exact (h letter p).2 ⟨a, hstep⟩
    · intro letter p himage
      exact (h letter p).1 himage

/-- Every DFA supplies its exact image definition rows. -/
theorem canonical_image_definitions {N : Nat} (M : DFA N) :
    ImageDefinitionRows M (imageOfDFA M) := by
  apply (image_definition_iff M (imageOfDFA M)).2
  intro letter p
  rfl

/-- Derive both transition-image projections from the same complete JointRows.
The input proof retains hstep from RoutePredecessor. The output proof retains
hd from OutputPredecessor. Neither projection is substituted for those facts. -/
theorem joint_image_projection {N K : Nat} (M : DFA N)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (raw : Fin N → MonitorState → Bool)
    (h : JointRows M K z last raw) :
    ImageProjectionRows (RcLeastWitness.Reach M) z (imageOfDFA M) := by
  classical
  refine ⟨?_, ?_⟩
  · intro target hnot p p'
    by_cases hr : RcLeastWitness.Reach M target p p'
    · rcases h.full_rc_predecessor target p p' hr with hs | hp
      · exact False.elim (hnot hs.1)
      · rcases hp with ⟨letter, hpair, a, _hy, hstep⟩
        exact Or.inr ⟨letter, hpair, ⟨a, hstep⟩⟩
    · exact Or.inl hr
  · intro application _happlication a p'
    by_cases hz : z application.1 application.2 a p'
    · rcases h.full_output_predecessor.output_predecessor
        application.1 application.2 a p' hz with ⟨b, _hg, hd⟩
      exact Or.inr ⟨b, hd⟩
    · exact Or.inl hz

/-- Extend the original simultaneous witness by the canonical image of its
same reset DFA. All JointRows fields, original rows and finishing sources,
the same K, least Rc, selected Z, last and raw safety assignment are retained. -/
theorem concrete_image_witness {N K : Nat} (M : DFA N)
    (hn : ReachableNormal M K) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) :
    ∃ z : List Nat → Nat → Fin N → Fin N → Prop,
    ∃ last : Nat → Nat → Fin N → Prop,
    ∃ raw : Fin N → MonitorState → Bool,
      JointRows (resetTail M K) K z last raw ∧
      ImageDefinitionRows (resetTail M K) (imageOfDFA (resetTail M K)) ∧
      ImageProjectionRows (RcLeastWitness.Reach (resetTail M K)) z
        (imageOfDFA (resetTail M K)) := by
  obtain ⟨z, last, raw, hjoint⟩ := concrete_strengthened_witness M hn hc hs hseed
  exact ⟨z, last, raw, hjoint, canonical_image_definitions (resetTail M K),
    joint_image_projection (resetTail M K) z last raw hjoint⟩

#print axioms image_definition_iff
#print axioms canonical_image_definitions
#print axioms joint_image_projection
#print axioms concrete_image_witness
end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage
