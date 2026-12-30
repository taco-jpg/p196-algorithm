import OuterChargeNormalizedNonrecurrence
import Lean.PrivateName

/-!
Finite-alphabet escape on the SAME original normalized-left trace.
The finite lists below are symbolic covers. No concrete cap census,
clock predicate, or state table is evaluated.
-/
namespace Fusion196.NormalizedLeftCapEscape
open Fusion196.PhysicalLanguage
open Fusion196.LiteralNormalizedLeft
open Fusion196.OpposedOuterFusion
open Fusion196.OpposedFusionCharge (left_trace_physical)
open Fusion196.NormalizedLeftNonrecurrence
open Fusion196.OuterChargeNormalizedNonrecurrence
set_option autoImplicit false
set_option Elab.async false

/-- Reuse the exact previously reviewed physical prefix bound. -/
macro "originalPhysicalCapBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `OuterChargeNormalizedLeftBridge
    `Fusion196.OuterChargeNormalizedLeftBridge.physical_left_bounds))

private def boundedCaps : Nat → List (List Nat)
  | 0 => [[]]
  | M+1 =>
    [] :: (List.range 19).flatMap
      (fun x => (boundedCaps M).map (fun B => x::B))

private def boundedStates (M : Nat) : List Left :=
  (boundedCaps M).flatMap (fun B => [(B,6),(B,12)])

private theorem mem_boundedCaps (M : Nat) (B : List Nat)
    (hlen : B.length≤M) (hbound : ∀ x∈B,x≤18) :
    B∈boundedCaps M := by
  induction M generalizing B with
  | zero =>
    have he : B=[] := List.length_eq_zero_iff.mp (by omega)
    subst B
    exact List.mem_cons_self
  | succ M ih =>
    cases B with
    | nil => exact List.mem_cons_self
    | cons x B =>
      have hx : x≤18 := hbound x List.mem_cons_self
      have hlen' : B.length≤M := by
        have h : B.length+1≤M+1 := hlen
        omega
      have hbound' : ∀ y∈B,y≤18 :=
        fun y hy => hbound y (List.mem_cons_of_mem x hy)
      have hm := ih B hlen' hbound'
      apply List.mem_cons.mpr
      right
      apply List.mem_flatMap.mpr
      refine ⟨x,List.mem_range.mpr (by omega),?_⟩
      exact List.mem_map.mpr ⟨B,hm,rfl⟩

private theorem mem_boundedStates (M : Nat) (q : Left)
    (hlen : q.1.length≤M) (hbound : ∀ x∈q.1,x≤18)
    (hs : q.2=6 ∨ q.2=12) :
    q∈boundedStates M := by
  apply List.mem_flatMap.mpr
  refine ⟨q.1,mem_boundedCaps M q.1 hlen hbound,?_⟩
  rcases hs with h6|h12
  · exact List.mem_cons.mpr (Or.inl (Prod.ext rfl h6))
  · exact List.mem_cons.mpr (Or.inr
      (List.mem_cons.mpr (Or.inl (Prod.ext rfl h12))))

/-- Every finite state list is eventually avoided by a tail with no
repeated complete states. The bound may depend on the last visit. -/
private theorem eventually_avoids_finite (f : Nat→Left) (N : Nat)
    (hne : ∀ i j,N≤i→i<j→f i≠f j) (S : List Left) :
    ∃ T,N≤T ∧ ∀ t,T≤t→f t∉S := by
  classical
  induction S with
  | nil =>
    refine ⟨N,Nat.le_refl N,?_⟩
    intro t ht
    exact List.not_mem_nil
  | cons p S ih =>
    obtain ⟨T,hNT,havoid⟩ := ih
    by_cases hex : ∃ n,T≤n ∧ f n=p
    · obtain ⟨n,hn,hp⟩ := hex
      refine ⟨n+1,by omega,?_⟩
      intro t ht hmem
      rcases List.mem_cons.mp hmem with he|hm
      · exact (hne n t (by omega) (by omega)) (hp.trans he.symm)
      · exact havoid t (by omega) hm
    · refine ⟨T,hNT,?_⟩
      intro t ht hmem
      rcases List.mem_cons.mp hmem with he|hm
      · exact hex ⟨t,ht,he⟩
      · exact havoid t ht hm

private theorem physical_states_escape (f : Nat→Left) (N : Nat)
    (hvalid : ∀ t,Physical ((leftSample (f t)).word 1) ∧
      ((f t).2=6 ∨ (f t).2=12))
    (hne : ∀ i j,N≤i→i<j→f i≠f j) (M : Nat) :
    ∃ T,N≤T ∧ ∀ t,T≤t→M<(f t).1.length := by
  obtain ⟨T,hNT,havoid⟩ :=
    eventually_avoids_finite f N hne (boundedStates M)
  refine ⟨T,hNT,?_⟩
  intro t ht
  by_cases hM : M<(f t).1.length
  · exact hM
  · have hp := hvalid t
    have hb := originalPhysicalCapBounds (f t).1 (f t).2 hp.1
    have hm := mem_boundedStates M (f t) (by omega) hb hp.2
    exact False.elim (havoid t ht hm)

/-- Every bounded complete-cap region is visited only finitely often
after eventual alternation of the original normalized-left clock.
No bound on the last visit time is asserted. -/
theorem eventually_alternating_left_caps_escape
    (q : Left) (N r : Nat)
    (hp : Physical ((leftSample q).word 1))
    (hs : q.2=6 ∨ q.2=12)
    (hclock : ∀ n,N≤n→clock (leftAt q n)=(n+r)%2) :
    ∀ M,∃ T,N≤T ∧ ∀ t,T≤t→M<(leftAt q t).1.length := by
  intro M
  exact physical_states_escape (leftAt q) N
    (left_trace_physical q hp hs)
    (fun i j hi hij =>
      eventually_alternating_left_states_distinct q N r hp hs hclock i j hi hij) M

/-- The SAME escape conclusion for the original Charge.step iterator
with its unchanged reverse-normalization carry. -/
theorem eventually_alternating_charge_caps_escape
    (q : Left) (N r : Nat)
    (hp : Physical ((leftSample q).word 1))
    (hs : q.2=6 ∨ q.2=12)
    (hcarry : ∀ n,N≤n→chargeCarry (chargeStateAt q n)=(n+r)%2) :
    ∀ M,∃ T,N≤T ∧ ∀ t,T≤t→M<(chargeStateAt q t).1.length := by
  intro M
  have hvalid (t : Nat) :
      Physical ((leftSample (chargeStateAt q t)).word 1) ∧
      ((chargeStateAt q t).2=6 ∨ (chargeStateAt q t).2=12) := by
    rw [chargeStateAt_eq_leftAt q hp hs t]
    exact left_trace_physical q hp hs t
  exact physical_states_escape (chargeStateAt q) N hvalid
    (fun i j hi hij =>
      eventually_alternating_charge_states_distinct q N r hp hs hcarry i j hi hij) M

#print axioms eventually_alternating_left_caps_escape
#print axioms eventually_alternating_charge_caps_escape
end Fusion196.NormalizedLeftCapEscape
