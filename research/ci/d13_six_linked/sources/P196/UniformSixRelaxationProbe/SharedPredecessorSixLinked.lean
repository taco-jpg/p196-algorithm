import P196.UniformSixRelaxationProbe.SharedPredecessorSixWithGap

/-! A finite necessary relation with two linked inward predecessor layers.
Both existing six-row bodies and both even-gap guards use the SAME outer
coefficient/inlet witnesses. The inner high ports are the actual quotients
(v_i+h_i)/10, not independent choices. The extra bounded value v5 is the
actual target coefficient; no inlet or high carry is requested at row five.
No temporal period, realization converse, or finite-table claim is asserted. -/
namespace UniformSixRelaxationProbe.SharedPredecessorSixLinked
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Bounds for the two five-source layers and the outer target coefficient. -/
def WitnessBounds
    (v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 v5 : Nat)
    (n0 j0 n1 j1 n2 j2 n3 j3 n4 j4 : Nat) : Prop :=
  SharedPredecessorSixWithGap.WitnessBounds v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 ∧
  v5<19 ∧
  SharedPredecessorSixWithGap.WitnessBounds n0 j0 n1 j1 n2 j2 n3 j3 n4 j4

/-- Both old bodies and guards lie inside one shared witness scope.
The inner observed coefficients/inlets are exactly the outer v/k values. -/
def WitnessBody
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat)
    (v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 v5 : Nat)
    (n0 j0 n1 j1 n2 j2 n3 j3 n4 j4 : Nat) : Prop :=
  SharedPredecessorSixWithGap.WitnessBody
    a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
    v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 ∧
  EvenLargeGapTurn.EvenGapGuard v0 v1 v2 v3 k1 ∧
  SharedPredecessorSixWithGap.WitnessBody
    v0 v1 v2 v3 v4 v5 k0 k1 k2 k3 k4
      ((v0+h0)/10) ((v1+h1)/10) ((v2+h2)/10) ((v3+h3)/10) ((v4+h4)/10)
    n0 j0 n1 j1 n2 j2 n3 j3 n4 j4 ∧
  EvenLargeGapTurn.EvenGapGuard n0 n1 n2 n3 j1

private def decideAnd {p q : Prop} (dp : Decidable p) (dq : Decidable q) :
    Decidable (p ∧ q) :=
  match dp with
  | Decidable.isFalse hp => Decidable.isFalse (fun h => hp h.1)
  | Decidable.isTrue hp =>
    match dq with
    | Decidable.isFalse hq => Decidable.isFalse (fun h => hq h.2)
    | Decidable.isTrue hq => Decidable.isTrue ⟨hp,hq⟩

instance witnessBodyDecidable
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat)
    (v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 v5 : Nat)
    (n0 j0 n1 j1 n2 j2 n3 j3 n4 j4 : Nat) :
    Decidable (WitnessBody a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
      v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 v5 n0 j0 n1 j1 n2 j2 n3 j3 n4 j4) := by
  unfold WitnessBody
  exact decideAnd
    (SharedPredecessorSixWithGap.witnessBodyDecidable
      a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
      v0 k0 v1 k1 v2 k2 v3 k3 v4 k4)
    (decideAnd inferInstance
      (decideAnd
        (SharedPredecessorSixWithGap.witnessBodyDecidable
          v0 v1 v2 v3 v4 v5 k0 k1 k2 k3 k4
          ((v0+h0)/10) ((v1+h1)/10) ((v2+h2)/10) ((v3+h3)/10) ((v4+h4)/10)
          n0 j0 n1 j1 n2 j2 n3 j3 n4 j4)
        inferInstance))

/-- Bounded existential support for both layers. Rejection requires absence
of EVERY outer witness and EVERY compatible inner witness; failure to extend
one selected witness of the older support relation is insufficient. -/
def Supported (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) : Prop :=
  ∃ v0 : Nat, v0<19 ∧
  ∃ k0 : Nat, k0<2 ∧
  ∃ v1 : Nat, v1<19 ∧
  ∃ k1 : Nat, k1<2 ∧
  ∃ v2 : Nat, v2<19 ∧
  ∃ k2 : Nat, k2<2 ∧
  ∃ v3 : Nat, v3<19 ∧
  ∃ k3 : Nat, k3<2 ∧
  ∃ v4 : Nat, v4<19 ∧
  ∃ k4 : Nat, k4<2 ∧
  ∃ v5 : Nat, v5<19 ∧
  ∃ n0 : Nat, n0<19 ∧
  ∃ j0 : Nat, j0<2 ∧
  ∃ n1 : Nat, n1<19 ∧
  ∃ j1 : Nat, j1<2 ∧
  ∃ n2 : Nat, n2<19 ∧
  ∃ j2 : Nat, j2<2 ∧
  ∃ n3 : Nat, n3<19 ∧
  ∃ j3 : Nat, j3<2 ∧
  ∃ n4 : Nat, n4<19 ∧
  ∃ j4 : Nat, j4<2 ∧
    WitnessBody a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
      v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 v5 n0 j0 n1 j1 n2 j2 n3 j3 n4 j4

instance supportedDecidable
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) :
    Decidable (Supported a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) := by
  unfold Supported
  refine @Nat.decidableExistsLT _ (fun v0 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun k0 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun v1 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun k1 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun v2 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun k2 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun v3 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun k3 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun v4 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun k4 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun v5 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun n0 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun j0 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun n1 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun j1 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun n2 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun j2 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun n3 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun j3 => ?_) 2
  refine @Nat.decidableExistsLT _ (fun n4 => ?_) 19
  refine @Nat.decidableExistsLT _ (fun j4 => ?_) 2
  exact witnessBodyDecidable a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
    v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 v5 n0 j0 n1 j1 n2 j2 n3 j3 n4 j4

/-- Forgetting the second layer recovers the accepted outer support relation. -/
theorem supported_implies_outer
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat)
    (hs : Supported a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4) :
    SharedPredecessorSixWithGap.Supported a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 := by
  rcases hs with ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
    v3,hv3,k3,hk3,v4,hv4,k4,hk4,_v5,_hv5,
    _n0,_hn0,_j0,_hj0,_n1,_hn1,_j1,_hj1,_n2,_hn2,_j2,_hj2,
    _n3,_hn3,_j3,_hj3,_n4,_hn4,_j4,_hj4,hbody⟩
  exact ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,v3,hv3,k3,hk3,v4,hv4,k4,hk4,
    hbody.1,hbody.2.1⟩

private theorem remainder_sum_lt_nineteen (a b z : Nat)
    (hz : z=a%10+b%10) : z<19 := by
  have ha := Nat.mod_lt a (by decide : 0<10)
  have hb := Nat.mod_lt b (by decide : 0<10)
  omega

/-- The two layers use actual coefficients/inlets at c-2 and c-3.
The accepted actual-witness theorem and gap guard are applied at c and c-1.
The final v5 bound comes from the inner body's last even update, so its
target may equal T. All high identities use only source rows zero to four. -/
theorem fields_witness_facts {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+5≤c) :
    WitnessBounds
      (Fields.column E t (c-2))
      (Fields.inlet E t (c-2))
      (Fields.column E (t+1) (c-2))
      (Fields.inlet E (t+1) (c-2))
      (Fields.column E (t+2) (c-2))
      (Fields.inlet E (t+2) (c-2))
      (Fields.column E (t+3) (c-2))
      (Fields.inlet E (t+3) (c-2))
      (Fields.column E (t+4) (c-2))
      (Fields.inlet E (t+4) (c-2))
      (Fields.column E (t+5) (c-2))
      (Fields.column E t (c-3))
      (Fields.inlet E t (c-3))
      (Fields.column E (t+1) (c-3))
      (Fields.inlet E (t+1) (c-3))
      (Fields.column E (t+2) (c-3))
      (Fields.inlet E (t+2) (c-3))
      (Fields.column E (t+3) (c-3))
      (Fields.inlet E (t+3) (c-3))
      (Fields.column E (t+4) (c-3))
      (Fields.inlet E (t+4) (c-3)) ∧
    WitnessBody
      (Fields.column E t (c-1))
      (Fields.column E (t+1) (c-1))
      (Fields.column E (t+2) (c-1))
      (Fields.column E (t+3) (c-1))
      (Fields.column E (t+4) (c-1))
      (Fields.column E (t+5) (c-1))
      (Fields.inlet E t (c-1))
      (Fields.inlet E (t+1) (c-1))
      (Fields.inlet E (t+2) (c-1))
      (Fields.inlet E (t+3) (c-1))
      (Fields.inlet E (t+4) (c-1))
      (Fields.high E t (c-1))
      (Fields.high E (t+1) (c-1))
      (Fields.high E (t+2) (c-1))
      (Fields.high E (t+3) (c-1))
      (Fields.high E (t+4) (c-1))
      (Fields.column E t (c-2))
      (Fields.inlet E t (c-2))
      (Fields.column E (t+1) (c-2))
      (Fields.inlet E (t+1) (c-2))
      (Fields.column E (t+2) (c-2))
      (Fields.inlet E (t+2) (c-2))
      (Fields.column E (t+3) (c-2))
      (Fields.inlet E (t+3) (c-2))
      (Fields.column E (t+4) (c-2))
      (Fields.inlet E (t+4) (c-2))
      (Fields.column E (t+5) (c-2))
      (Fields.column E t (c-3))
      (Fields.inlet E t (c-3))
      (Fields.column E (t+1) (c-3))
      (Fields.inlet E (t+1) (c-3))
      (Fields.column E (t+2) (c-3))
      (Fields.inlet E (t+2) (c-3))
      (Fields.column E (t+3) (c-3))
      (Fields.inlet E (t+3) (c-3))
      (Fields.column E (t+4) (c-3))
      (Fields.inlet E (t+4) (c-3)) := by
  have ho0 := ho t (Nat.le_refl _) (by omega)
  have hc1 : (c-1)+2<M := by omega
  have hs1 : c-1-1=c-2 := by omega
  have hs2 : c-1-2=c-3 := by omega
  have hsHigh : c-2+1=c-1 := by omega
  have outerOrigin : ∀ u, t≤u → u≤t+5 → origin u+4≤c := by
    intro u hu hu5
    have hm := ho u hu hu5
    omega
  have innerOrigin : ∀ u, t≤u → u≤t+5 → origin u+4≤c-1 := by
    intro u hu hu5
    have hm := ho u hu hu5
    omega
  have highIdentity (i : Nat) (hi : i≤4) :
      Fields.high E (t+i) (c-2)=
        (Fields.column E (t+i) (c-2)+Fields.high E (t+i) (c-1))/10 := by
    have hm := ho (t+i) (by omega) (by omega)
    simpa only [hsHigh] using
      Physical.high_step E h (t+i) (c-2) (by omega) (by omega) (by omega)
  have hh0 : Fields.high E t (c-2)=
      (Fields.column E t (c-2)+Fields.high E t (c-1))/10 := by
    simpa only [Nat.add_zero] using highIdentity 0 (by decide)
  have hh1 := highIdentity 1 (by decide)
  have hh2 := highIdentity 2 (by decide)
  have hh3 := highIdentity 3 (by decide)
  have hh4 := highIdentity 4 (by decide)
  have outerFacts := SharedPredecessorSixWithGap.fields_witness_facts
    E h t c ht hc heven outerOrigin
  have outerGuard := EvenLargeGapTurn.fields_hidden_gap_guard
    E h t c ht hc heven outerOrigin
  have innerFacts := SharedPredecessorSixWithGap.fields_witness_facts
    E h t (c-1) ht hc1 heven innerOrigin
  have innerGuard := EvenLargeGapTurn.fields_hidden_gap_guard
    E h t (c-1) ht hc1 heven innerOrigin
  simp only [hs1,hs2] at innerFacts
  simp only [hs2] at innerGuard
  have innerBody := innerFacts.2
  rw [hh0,hh1,hh2,hh3,hh4] at innerBody
  have finalEquation := innerBody
  rcases finalEquation with ⟨_,_,_,_,_,_,_,hfinal,_⟩
  have hv5 := remainder_sum_lt_nineteen _ _ _ hfinal
  exact ⟨⟨outerFacts.1,hv5,innerFacts.1⟩,
    outerFacts.2,outerGuard,innerBody,innerGuard⟩

/-- Package the SAME actual two-layer witness in the finite relation. -/
theorem fields_supported {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+5≤c) :
    Supported
      (Fields.column E t (c-1))
      (Fields.column E (t+1) (c-1))
      (Fields.column E (t+2) (c-1))
      (Fields.column E (t+3) (c-1))
      (Fields.column E (t+4) (c-1))
      (Fields.column E (t+5) (c-1))
      (Fields.inlet E t (c-1))
      (Fields.inlet E (t+1) (c-1))
      (Fields.inlet E (t+2) (c-1))
      (Fields.inlet E (t+3) (c-1))
      (Fields.inlet E (t+4) (c-1))
      (Fields.high E t (c-1))
      (Fields.high E (t+1) (c-1))
      (Fields.high E (t+2) (c-1))
      (Fields.high E (t+3) (c-1))
      (Fields.high E (t+4) (c-1)) := by
  obtain ⟨hbound,hbody⟩ := fields_witness_facts E h t c ht hc heven ho
  rcases hbound with ⟨houter,hv5,hinner⟩
  rcases houter with ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4⟩
  rcases hinner with ⟨hn0,hj0,hn1,hj1,hn2,hj2,hn3,hj3,hn4,hj4⟩
  exact ⟨
    (Fields.column E t (c-2)),hv0,
    (Fields.inlet E t (c-2)),hk0,
    (Fields.column E (t+1) (c-2)),hv1,
    (Fields.inlet E (t+1) (c-2)),hk1,
    (Fields.column E (t+2) (c-2)),hv2,
    (Fields.inlet E (t+2) (c-2)),hk2,
    (Fields.column E (t+3) (c-2)),hv3,
    (Fields.inlet E (t+3) (c-2)),hk3,
    (Fields.column E (t+4) (c-2)),hv4,
    (Fields.inlet E (t+4) (c-2)),hk4,
    (Fields.column E (t+5) (c-2)),hv5,
    (Fields.column E t (c-3)),hn0,
    (Fields.inlet E t (c-3)),hj0,
    (Fields.column E (t+1) (c-3)),hn1,
    (Fields.inlet E (t+1) (c-3)),hj1,
    (Fields.column E (t+2) (c-3)),hn2,
    (Fields.inlet E (t+2) (c-3)),hj2,
    (Fields.column E (t+3) (c-3)),hn3,
    (Fields.inlet E (t+3) (c-3)),hj3,
    (Fields.column E (t+4) (c-3)),hn4,
    (Fields.inlet E (t+4) (c-3)),hj4,
    hbody⟩

/-- The original First228 contract supplies precisely the required finite
laws. Row five is only a coefficient target, with no terminal inlet bound. -/
theorem first228_supported
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+5≤c) :
    Supported
      (SpatialFourRigidity.column Q t (c-1))
      (SpatialFourRigidity.column Q (t+1) (c-1))
      (SpatialFourRigidity.column Q (t+2) (c-1))
      (SpatialFourRigidity.column Q (t+3) (c-1))
      (SpatialFourRigidity.column Q (t+4) (c-1))
      (SpatialFourRigidity.column Q (t+5) (c-1))
      (Fields.inlet (edge228 Q) t (c-1))
      (Fields.inlet (edge228 Q) (t+1) (c-1))
      (Fields.inlet (edge228 Q) (t+2) (c-1))
      (Fields.inlet (edge228 Q) (t+3) (c-1))
      (Fields.inlet (edge228 Q) (t+4) (c-1))
      (Fields.high (edge228 Q) t (c-1))
      (Fields.high (edge228 Q) (t+1) (c-1))
      (Fields.high (edge228 Q) (t+2) (c-1))
      (Fields.high (edge228 Q) (t+3) (c-1))
      (Fields.high (edge228 Q) (t+4) (c-1)) := by
  exact fields_supported (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+5)) t c
    (Nat.le_refl _) hc heven ho

#print axioms supported_implies_outer
#print axioms fields_witness_facts
#print axioms fields_supported
#print axioms first228_supported
end UniformSixRelaxationProbe.SharedPredecessorSixLinked
