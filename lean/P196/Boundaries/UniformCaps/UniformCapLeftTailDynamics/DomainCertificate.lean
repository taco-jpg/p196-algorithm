import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainForward
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainBackward

/-! All-phase necessary last-cell domains. The actual228 closure is retained.
The finite data checks are separate, bounded kernel replay units. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

private theorem returning_forward (r : Fin 2) (Q : Nat → List Nat)
    (h : ReturningLeftCap r.val Q) : ∀ n, n≤228 →
    (Q (n%228)).getLastD 0∈forwardDomain r.val n := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [(domain_seeds r).1]
    simpa only [Nat.zero_mod,List.mem_singleton] using returning_left_root_last r.val Q h
  | succ n ih =>
    intro hn
    have hnlt : n<228 := by omega
    have hs := returning_left_phase_step r.val Q h n hnlt
    have hprev := ih (by omega)
    rw [Nat.mod_eq_of_lt hnlt] at hprev
    exact forward_domain_closed r ⟨n,hnlt⟩ _ _ hprev hs

private theorem returning_backward (r : Fin 2) (Q : Nat → List Nat)
    (h : ReturningLeftCap r.val Q) : ∀ k, k≤228 →
    (Q ((228-k)%228)).getLastD 0∈backwardDomain r.val (228-k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero,Nat.mod_self]
    rw [(domain_seeds r).2]
    simpa only [List.mem_singleton] using returning_left_root_last r.val Q h
  | succ k ih =>
    intro hk
    let t := 228-(k+1)
    have ht : t<228 := by dsimp [t]; omega
    have heq : t+1=228-k := by dsimp [t]; omega
    have hnext := ih (by omega)
    rw [← heq] at hnext
    have hs := returning_left_phase_step r.val Q h t ht
    have hb := returning_left_last_bound r.val Q h t ht
    have hp := backward_domain_closed r ⟨t,ht⟩ _ _ hb hnext hs
    simpa only [t,Nat.mod_eq_of_lt ht] using hp

/-- The actual closing edge is used; shorter cap periods are not assumed. -/
theorem returning_left_domain (r : Fin 2) (Q : Nat → List Nat)
    (h : ReturningLeftCap r.val Q) (t : Fin 228) :
    (Q t.val).getLastD 0∈admissibleLast r.val t.val := by
  have hf := returning_forward r Q h t.val (by omega)
  rw [Nat.mod_eq_of_lt t.isLt] at hf
  have hb := returning_backward r Q h (228-t.val) (by omega)
  have he : 228-(228-t.val)=t.val := by omega
  rw [he,Nat.mod_eq_of_lt t.isLt] at hb
  exact List.mem_filter.mpr ⟨hf,by simpa only [decide_eq_true_eq] using hb⟩

theorem checked_left_domain (r : Fin 2) (rows : List (List Nat))
    (h : leftRowsB r.val rows=true) (t : Fin 228) :
    (rowFn rows t.val).getLastD 0∈admissibleLast r.val t.val := by
  exact returning_left_domain r (rowFn rows)
    (returning_left_of_checked r.val rows h) t

#print axioms phase_step_iff_mem_outcomes
#print axioms forward_domain_closed
#print axioms backward_domain_closed
#print axioms returning_left_domain
#print axioms checked_left_domain
end UniformCapLeftTailDomains
