import P196.UniformSixRelaxationProbe.StationaryTripleProjection

/-!
Coherent lifting of selected projected stationary-triple paths.

The index map selects one outgoing edge per indexed position.
Each chosen source row is retained, and its old target is replaced
by the source row selected at the next position.

No fourth-column update, physical cap realization, First228 witness,
graph enumeration, or recurrent-component assertion is made here.
-/

namespace UniformSixRelaxationProbe.StationaryTriplePathLift

open StationaryTripleCycle StationaryTripleProjection

universe u

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The target of an original edge can be replaced by a bounded row
with the same visible coefficients and low quotient.

The source is unchanged. Replacing the source by an arbitrary row
with the same projection would be invalid at even phases. -/
theorem step_replace_target
    (p : Phase) (s t u : Row)
    (h : Step p s t)
    (he : project t = project u)
    (hv : u.v ≤ 18) (hi : u.inlet ≤ 1) :
    Step p s u := by
  rcases h with ⟨hs, ht, hw, hz, hx⟩
  have hpu : ValidNode (next p) (project u) := by
    rw [← he]
    exact valid_project (next p) t ht
  have hu : Valid (next p) u :=
    valid_of_project (next p) u hpu hv hi
  have htw : t.w = u.w := congrArg Vertex.w he
  have htz : t.z = u.z := congrArg Vertex.z he
  have htx : t.x = u.x := congrArg Vertex.x he
  exact ⟨hs, hu,
    htw.symm.trans hw,
    htz.symm.trans hz,
    htx.symm.trans hx⟩

/-- Every selected projected functional graph has a coherent original
Row lift.

The phases label individual edges. No phase-coherence premise is
needed for this abstract statement. A temporal interpretation should
separately retain p(f i) = next(p i).

Repeated projected vertices may receive different hidden ports at
different indexed positions. This is not a simultaneous state-only
section realizing every outgoing branch of a multivalued graph. -/
theorem functional_edge_lift
    {I : Type u}
    (f : I → I) (p : I → Phase) (V : I → Vertex)
    (h : ∀ i, Edge (p i) (V i) (V (f i))) :
    ∃ R : I → Row,
      (∀ i, project (R i) = V i) ∧
      (∀ i, Step (p i) (R i) (R (f i))) := by
  classical
  have witness (i : I) :
      ∃ a b : Row,
        project a = V i ∧
        project b = V (f i) ∧
        Step (p i) a b :=
    edge_lift (p i) (V i) (V (f i)) (h i)
  let A : I → Row :=
    fun i => Classical.choose (witness i)
  let B : I → Row :=
    fun i =>
      Classical.choose (Classical.choose_spec (witness i))
  have selected (i : I) :
      project (A i) = V i ∧
      project (B i) = V (f i) ∧
      Step (p i) (A i) (B i) := by
    dsimp only [A, B]
    exact Classical.choose_spec
      (Classical.choose_spec (witness i))
  refine ⟨A, ?_, ?_⟩
  · intro i
    exact (selected i).1
  · intro i
    have htarget :
        project (B i) = project (A (f i)) :=
      (selected i).2.1.trans ((selected (f i)).1.symm)
    have hnextvalid :
        Valid (p (f i)) (A (f i)) :=
      (selected (f i)).2.2.1
    rcases hnextvalid with ⟨_, _, _, hv, hi, _⟩
    exact step_replace_target
      (p i) (A i) (B i) (A (f i))
      (selected i).2.2 htarget hv hi

/-- Exact equivalence for a selected projected functional graph.

In particular, taking I=Nat and f(t)=t+1 gives an infinite path lift.
Taking I=Fin L and the cyclic successor includes the closing edge.
Neither specialization adds a physical hidden-column update law. -/
theorem functional_edge_lift_iff
    {I : Type u}
    (f : I → I) (p : I → Phase) (V : I → Vertex) :
    (∀ i, Edge (p i) (V i) (V (f i))) ↔
    ∃ R : I → Row,
      (∀ i, project (R i) = V i) ∧
      (∀ i, Step (p i) (R i) (R (f i))) := by
  constructor
  · intro h
    exact functional_edge_lift f p V h
  · rintro ⟨R, hproject, hstep⟩
    intro i
    have he :=
      step_project (p i) (R i) (R (f i)) (hstep i)
    rw [hproject i, hproject (f i)] at he
    exact he

/-- The accepted five-row filters depend only on the visible w/z/x
coordinates. Equality of projections is therefore sufficient to
transport them in both directions.

This statement concerns precisely StationaryTripleCycle.Filters.
It does not transfer predicates involving a coherent hidden fourth
column or a physical realization. -/
theorem filters_replace
    (p : Phase)
    (a b c d e a' b' c' d' e' : Row)
    (ha : project a = project a')
    (hb : project b = project b')
    (hc : project c = project c')
    (hd : project d = project d')
    (he : project e = project e') :
    Filters p a b c d e ↔ Filters p a' b' c' d' e' := by
  have haw : a.w = a'.w := congrArg Vertex.w ha
  have haz : a.z = a'.z := congrArg Vertex.z ha
  have hax : a.x = a'.x := congrArg Vertex.x ha
  have hbw : b.w = b'.w := congrArg Vertex.w hb
  have hbz : b.z = b'.z := congrArg Vertex.z hb
  have hbx : b.x = b'.x := congrArg Vertex.x hb
  have hcw : c.w = c'.w := congrArg Vertex.w hc
  have hcz : c.z = c'.z := congrArg Vertex.z hc
  have hcx : c.x = c'.x := congrArg Vertex.x hc
  have hdw : d.w = d'.w := congrArg Vertex.w hd
  have hdz : d.z = d'.z := congrArg Vertex.z hd
  have hdx : d.x = d'.x := congrArg Vertex.x hd
  have hew : e.w = e'.w := congrArg Vertex.w he
  have hez : e.z = e'.z := congrArg Vertex.z he
  have hex : e.x = e'.x := congrArg Vertex.x he
  unfold Filters
  rw [haw, haz, hax, hbw, hbz, hbx,
    hcw, hcz, hcx, hdw, hdz, hdx, hew, hez, hex]

/-- Projected edges and the original visible-column filters can be
realized by one coherent Row family with the same projections. -/
theorem functional_certificate_lift
    {I : Type u}
    (f : I → I) (p : I → Phase) (A : I → Row)
    (hedge : ∀ i,
      Edge (p i) (project (A i)) (project (A (f i))))
    (hfilters : ∀ i,
      Filters (p i)
        (A i)
        (A (f i))
        (A (f (f i)))
        (A (f (f (f i))))
        (A (f (f (f (f i)))))) :
    ∃ R : I → Row,
      (∀ i, project (R i) = project (A i)) ∧
      (∀ i,
        Certificate (p i)
          (R i)
          (R (f i))
          (R (f (f i)))
          (R (f (f (f i))))
          (R (f (f (f (f i)))))) := by
  obtain ⟨R, hproject, hstep⟩ :=
    functional_edge_lift f p (fun i => project (A i)) hedge
  refine ⟨R, hproject, ?_⟩
  intro i
  refine ⟨hstep i, ?_⟩
  exact
    (filters_replace (p i)
      (R i)
      (R (f i))
      (R (f (f i)))
      (R (f (f (f i))))
      (R (f (f (f (f i)))))
      (A i)
      (A (f i))
      (A (f (f i)))
      (A (f (f (f i))))
      (A (f (f (f (f i)))))
      (hproject i)
      (hproject (f i))
      (hproject (f (f i)))
      (hproject (f (f (f i))))
      (hproject (f (f (f (f i)))))).mpr
      (hfilters i)

/-- Exact filtered-path equivalence for the original Certificate.

The supplied representatives A need not already form original edges.
Only their projections and visible-column filters are prescribed.
The resulting R family supplies the coherent original edge witnesses. -/
theorem functional_certificate_lift_iff
    {I : Type u}
    (f : I → I) (p : I → Phase) (A : I → Row) :
    ((∀ i,
      Edge (p i) (project (A i)) (project (A (f i)))) ∧
     (∀ i,
      Filters (p i)
        (A i)
        (A (f i))
        (A (f (f i)))
        (A (f (f (f i))))
        (A (f (f (f (f i))))))) ↔
    ∃ R : I → Row,
      (∀ i, project (R i) = project (A i)) ∧
      (∀ i,
        Certificate (p i)
          (R i)
          (R (f i))
          (R (f (f i)))
          (R (f (f (f i))))
          (R (f (f (f (f i)))))) := by
  constructor
  · rintro ⟨hedge, hfilters⟩
    exact functional_certificate_lift f p A hedge hfilters
  · rintro ⟨R, hproject, hcertificate⟩
    constructor
    · intro i
      have he :=
        step_project (p i) (R i) (R (f i))
          (hcertificate i).1
      rw [hproject i, hproject (f i)] at he
      exact he
    · intro i
      exact
        (filters_replace (p i)
          (R i)
          (R (f i))
          (R (f (f i)))
          (R (f (f (f i))))
          (R (f (f (f (f i)))))
          (A i)
          (A (f i))
          (A (f (f i)))
          (A (f (f (f i))))
          (A (f (f (f (f i)))))
          (hproject i)
          (hproject (f i))
          (hproject (f (f i)))
          (hproject (f (f (f i))))
          (hproject (f (f (f (f i)))))).mp
          (hcertificate i).2

#print axioms step_replace_target
#print axioms functional_edge_lift
#print axioms functional_edge_lift_iff
#print axioms filters_replace
#print axioms functional_certificate_lift
#print axioms functional_certificate_lift_iff

end UniformSixRelaxationProbe.StationaryTriplePathLift
