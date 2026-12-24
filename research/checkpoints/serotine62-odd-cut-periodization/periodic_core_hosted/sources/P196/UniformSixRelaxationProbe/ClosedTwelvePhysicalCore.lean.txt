import P196.UniformSixRelaxationProbe.PeriodicObservedCore
import P196.UniformSixRelaxationProbe.CoherentFourthStream

/-!
Finite closed-observation consumers of the horizon-twelve core implication.

Only the four observed values at time twelve must equal their values at zero.
Their modulo-twelve extensions agree with the original observations throughout
the closed finite interval 0 through 12. Transport of the original coherent
contract keeps the same finite fourth-value/inlet functions and the same
edge-local fifth witnesses.

The original finite guards still have horizon t+2 <= 12. No guard from time
eleven through thirteen, hidden-port return, or infinite physical extension is
assumed or concluded. Both new endpoints remain source-only pending their own
compilation, replay and imported endpoint audit.
-/
namespace UniformSixRelaxationProbe.ClosedTwelvePhysicalCore

open MovingWall N76UniformTwoCap N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open CoherentFourthStream
open StationaryTripleCycle StationaryTripleProjection
open StationaryGraphCertificate StationaryTripleRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def extend12 (f : Nat → Nat) (t : Nat) : Nat := f (t % 12)

private theorem extend12_mod (f : Nat → Nat) (t : Nat) :
    extend12 f (t % 12) = extend12 f t := by
  simp only [extend12, Nat.mod_mod]

private theorem extend12_agrees
    (f : Nat → Nat) (hclose : f 12 = f 0)
    (t : Nat) (ht : t ≤ 12) : extend12 f t = f t := by
  by_cases heq : t = 12
  · subst t
    simpa only [extend12, Nat.mod_self] using hclose.symm
  · have hlt : t < 12 := by omega
    simp only [extend12, Nat.mod_eq_of_lt hlt]

/-- An original coherent twelve-edge prefix whose four observations
return at time twelve lies in the saved core throughout that actual
finite prefix. No return of the hidden fourth value or inlet is required. -/
theorem coherent_closed_twelve_in_saved_core
    (w z x b : Nat → Nat)
    (hc : CoherentFourthUpTo 12 (sixValue 0) w z x b)
    (hwclose : w 12 = w 0)
    (hzclose : z 12 = z 0)
    (hxclose : x 12 = x 0)
    (hbclose : b 12 = b 0) :
    ∀ t : Nat, t ≤ 12 → ∃ j : Fin coreCount,
      coreId j = encode (phase t) (Vertex.mk (w t) (z t) (x t) (b t)) := by
  let W : Nat → Nat := extend12 w
  let Z : Nat → Nat := extend12 z
  let X : Nat → Nat := extend12 x
  let B : Nat → Nat := extend12 b
  have hw : ∀ t, t ≤ 12 → W t = w t :=
    fun t ht => extend12_agrees w hwclose t ht
  have hz : ∀ t, t ≤ 12 → Z t = z t :=
    fun t ht => extend12_agrees z hzclose t ht
  have hx : ∀ t, t ≤ 12 → X t = x t :=
    fun t ht => extend12_agrees x hxclose t ht
  have hb : ∀ t, t ≤ 12 → B t = b t :=
    fun t ht => extend12_agrees b hbclose t ht
  have hcExtension : CoherentFourthUpTo 12 (sixValue 0) W Z X B := by
    rcases hc with ⟨v, k, hbounds, hedges, hguards⟩
    refine ⟨v, k, ?_, ?_, hguards⟩
    · intro t ht
      simpa only [hb t ht] using hbounds t ht
    · intro t ht
      obtain ⟨n, j, hn, hj, hk, hstep⟩ := hedges t ht
      refine ⟨n, j, hn, hj, hk, ?_⟩
      simpa only [hw t (by omega), hz t (by omega), hx t (by omega),
        hw (t + 1) (by omega), hz (t + 1) (by omega), hx (t + 1) (by omega)]
        using hstep
  have hobs :
      (∀ t, W (t % 12) = W t) ∧
      (∀ t, Z (t % 12) = Z t) ∧
      (∀ t, X (t % 12) = X t) ∧
      (∀ t, B (t % 12) = B t) :=
    ⟨extend12_mod w, extend12_mod z, extend12_mod x, extend12_mod b⟩
  have hcore := PeriodicObservedCore.coherent_twelve_in_saved_core
    W Z X B hobs hcExtension
  intro t ht
  obtain ⟨j, hj⟩ := hcore t
  exact ⟨j, by simpa only [hw t ht, hz t ht, hx t ht, hb t ht] using hj⟩

/-- The accepted field-to-fourth extraction supplies the finite coherent
prefix under its unchanged thirteen-row law horizon and absolute-coordinate
margins. All four actual observed returns are explicit. The conclusion is
restricted to the original physical times at most twelve. -/
theorem fields_closed_twelve_in_saved_core {M : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M 13) (K : Nat)
    (hK : K + 5 < M)
    (ho : ∀ t, t ≤ 12 → origin t + 3 ≤ K)
    (hu : ∀ t, t ≤ 12 →
      Fields.column E t (K + 3) = sixValue 0 t ∧
      Fields.column E t (K + 4) = sixValue 0 t)
    (hwclose : Fields.column E 12 K = Fields.column E 0 K)
    (hzclose : Fields.column E 12 (K + 1) = Fields.column E 0 (K + 1))
    (hxclose : Fields.column E 12 (K + 2) = Fields.column E 0 (K + 2))
    (hbclose : Fields.inlet E 12 K = Fields.inlet E 0 K) :
    ∀ t : Nat, t ≤ 12 → ∃ j : Fin coreCount,
      coreId j = encode (phase t)
        (Vertex.mk (Fields.column E t K)
          (Fields.column E t (K + 1)) (Fields.column E t (K + 2))
          (Fields.inlet E t K)) := by
  have hc := CoherentFourthStream.fields_coherent_fourth_up_to
    (T := 12) E h K hK ho hu
  exact coherent_closed_twelve_in_saved_core
    (fun t => Fields.column E t K)
    (fun t => Fields.column E t (K + 1))
    (fun t => Fields.column E t (K + 2))
    (fun t => Fields.inlet E t K)
    hc hwclose hzclose hxclose hbclose

#print axioms coherent_closed_twelve_in_saved_core
#print axioms fields_closed_twelve_in_saved_core

end UniformSixRelaxationProbe.ClosedTwelvePhysicalCore
