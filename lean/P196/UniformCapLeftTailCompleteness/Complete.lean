import P196.UniformCapLeftTailCompleteness.Support
import P196.UniformCapLeftTailDynamics.DomainForward
import P196.UniformCapLeftTailDynamics.DomainBackward
import P196.LayeredDomainCompleteness.Basic

/-! Pointwise exactness of the anchored scalar relaxation. A path here
retains one coefficient and existential local carries. It is not a list
of physical caps, an original First228 witness, or a decimal orbit. -/
namespace UniformCapLeftTailCompleteness
open UniformCapLeftTailDomains UniformCapLeftTailDynamics
open N76UniformCapAccounting LayeredDomainCompleteness
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The complete 228-edge scalar relaxation with its necessary root anchor.
The final edge has target `p 228 = p 0`. -/
def AnchoredScalarLoop (r : Nat) (p : Nat → Nat) : Prop :=
  p 0=uniformValue 0 r ∧ p 228=uniformValue 0 r ∧
  (∀ t, t≤228 → p t≤18) ∧
  ∀ t, t<228 → phaseStep r t (p t) (p (t+1))

theorem scalar_loop_domain (r : Fin 2) (p : Nat → Nat)
    (hp : AnchoredScalarLoop r.val p) (t : Nat) (ht : t≤228) :
    p t∈admissibleLast r.val t := by
  obtain ⟨hzero,hend,hbound,hedge⟩ := hp
  have hf : ∀ n, n≤228 → p n∈forwardDomain r.val n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [(domain_seeds r).1]
      exact List.mem_singleton.mpr hzero
    | succ n ih =>
      intro hn
      exact forward_domain_closed r ⟨n,by omega⟩ _ _ (ih (by omega))
        (hedge n (by omega))
  have hb : ∀ k, k≤228 → p (228-k)∈backwardDomain r.val (228-k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rw [(domain_seeds r).2]
      exact List.mem_singleton.mpr hend
    | succ k ih =>
      intro hk
      let s := 228-(k+1)
      have hs : s<228 := by dsimp [s]; omega
      have he : s+1=228-k := by dsimp [s]; omega
      have hnext := ih (by omega)
      rw [←he] at hnext
      exact backward_domain_closed r ⟨s,hs⟩ _ _ (hbound s (by omega)) hnext
        (hedge s hs)
  have ht' : 228-(228-t)=t := by omega
  have hb' := hb (228-t) (by omega)
  rw [ht'] at hb'
  exact List.mem_filter.mpr ⟨hf t ht,by simpa only [decide_eq_true_eq] using hb'⟩

/-- Every retained value occurs on some complete anchored scalar loop. -/
theorem every_domain_value (r : Fin 2) (t : Nat) (ht : t≤228)
    (x : Nat) (hx : x∈admissibleLast r.val t) :
    ∃ p : Nat → Nat, AnchoredScalarLoop r.val p ∧ p t=x := by
  have hzero : ∀ x, x∈admissibleLast r.val 0 → x=uniformValue 0 r.val := by
    intro x hx
    rw [(domain_endpoints r).1] at hx
    exact List.mem_singleton.mp hx
  have hend : ∀ x, x∈admissibleLast r.val 228 → x=uniformValue 0 r.val := by
    intro x hx
    rw [(domain_endpoints r).2] at hx
    exact List.mem_singleton.mp hx
  obtain ⟨p,hp0,hpT,hpt,hpD,hpE⟩ := every_value_on_anchored_path 228
    (fun n x => x∈admissibleLast r.val n) (phaseStep r.val)
    (uniformValue 0 r.val) hzero hend (domain_predecessor r) (domain_successor r)
    t ht x hx
  refine ⟨p,⟨hp0,hpT,?_,hpE⟩,hpt⟩
  intro n hn
  exact domain_bound r n hn (p n) (hpD n hn)

theorem mem_domain_iff_realizable (r : Fin 2) (t : Nat) (ht : t≤228) (x : Nat) :
    x∈admissibleLast r.val t ↔
      ∃ p : Nat → Nat, AnchoredScalarLoop r.val p ∧ p t=x := by
  constructor
  · exact every_domain_value r t ht x
  · rintro ⟨p,hp,hx⟩
    simpa only [hx] using scalar_loop_domain r p hp t ht

theorem scalar_loop_exists (r : Fin 2) :
    ∃ p : Nat → Nat, AnchoredScalarLoop r.val p := by
  obtain ⟨p,hp,_⟩ := every_domain_value r 0 (by decide)
    (uniformValue 0 r.val) (bulk_mem_domain r ⟨0,by decide⟩)
  exact ⟨p,hp⟩

/-- The existential path may depend on the selected phase. -/
theorem every_nonpinned_phase_has_countermodel (r : Fin 2) (t : Fin 228)
    (h : t.val∉refinedPinPhases r.val) :
    ∃ p : Nat → Nat, AnchoredScalarLoop r.val p ∧
      p t.val≠uniformValue t.val r.val := by
  obtain ⟨x,hx,hne⟩ := nonpinned_alternative r t h
  obtain ⟨p,hp,hpt⟩ := every_domain_value r t.val (by omega) x hx
  exact ⟨p,hp,by simpa only [hpt] using hne⟩

/-- The 38 pins are exactly the universal bulk pins of this model. -/
theorem pinned_iff_universally_bulk (r : Fin 2) (t : Fin 228) :
    t.val∈refinedPinPhases r.val ↔
      ∀ p : Nat → Nat, AnchoredScalarLoop r.val p →
        p t.val=uniformValue t.val r.val := by
  constructor
  · intro h p hp
    have hx := scalar_loop_domain r p hp t.val (by omega)
    rw [pinned_domain r t h] at hx
    exact List.mem_singleton.mp hx
  · intro h
    by_cases hn : t.val∈refinedPinPhases r.val
    · exact hn
    · obtain ⟨p,hp,hne⟩ := every_nonpinned_phase_has_countermodel r t hn
      exact False.elim (hne (h p hp))

/-- Exact characterization of all unary consequences of this relaxation. -/
theorem unary_condition_iff_domain (r : Fin 2) (t : Nat) (ht : t≤228)
    (P : Nat → Prop) :
    (∀ p : Nat → Nat, AnchoredScalarLoop r.val p → P (p t)) ↔
      ∀ x∈admissibleLast r.val t, P x := by
  constructor
  · intro h x hx
    obtain ⟨p,hp,hpt⟩ := every_domain_value r t ht x hx
    simpa only [hpt] using h p hp
  · intro h p hp
    exact h (p t) (scalar_loop_domain r p hp t ht)

#print axioms scalar_loop_domain
#print axioms every_domain_value
#print axioms mem_domain_iff_realizable
#print axioms scalar_loop_exists
#print axioms every_nonpinned_phase_has_countermodel
#print axioms pinned_iff_universally_bulk
#print axioms unary_condition_iff_domain
end UniformCapLeftTailCompleteness
