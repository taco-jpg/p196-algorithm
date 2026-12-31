import P196.CarrySwitchGlobalRank

/-! Exact rank-preserving maximal-mask transport.
Genuine source/target profiles and source-rank retention remain explicit.
No physical window, reserve-loss bound, or orbit entry is constructed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchGlobalRankTransport
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchGlobalRank
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
universe u

/-- Within one dimension, inclusion and a reverse rank bound force reverse
inclusion of infinite masks. Finite coordinate values may still differ. -/
theorem extends_reverse_of_rank_le (d : Nat) :
    ∀ p q : Fin d → Option Nat, Extends p q →
      infiniteRank d q ≤ infiniteRank d p → Extends q p := by
  induction d with
  | zero =>
      intro p q hpq hRank i hi
      exact Fin.elim0 i
  | succ d ih =>
      intro p q hpq hRank
      have hTailExtends : Extends (fun i : Fin d => p i.succ)
          (fun i : Fin d => q i.succ) :=
        fun i hi => hpq i.succ hi
      have hTailMono := infiniteRank_mono d
        (fun i => p i.succ) (fun i => q i.succ) hTailExtends
      have hHeads :
          (q 0 = none → p 0 = none) ∧
          (if q 0 = none then (1 : Nat) else 0) =
            (if p 0 = none then 1 else 0) := by
        by_cases hp0 : p 0 = none
        · refine ⟨(fun _ => hp0),?_⟩
          rw [if_pos (hpq 0 hp0),if_pos hp0]
        · have hq0 : q 0 ≠ none := by
            intro hq0
            have hBad := hRank
            change (if q 0 = none then 1 else 0) +
                infiniteRank d (fun i => q i.succ) ≤
              (if p 0 = none then 1 else 0) +
                infiniteRank d (fun i => p i.succ) at hBad
            rw [if_pos hq0,if_neg hp0] at hBad
            omega
          refine ⟨(fun hq => False.elim (hq0 hq)),?_⟩
          rw [if_neg hq0,if_neg hp0]
      have hTailLe : infiniteRank d (fun i => q i.succ) ≤
          infiniteRank d (fun i => p i.succ) := by
        change (if q 0 = none then 1 else 0) +
            infiniteRank d (fun i => q i.succ) ≤
          (if p 0 = none then 1 else 0) +
            infiniteRank d (fun i => p i.succ) at hRank
        rw [hHeads.2] at hRank
        omega
      have hTailBack := ih (fun i => p i.succ)
        (fun i => q i.succ) hTailExtends hTailLe
      intro i
      exact Fin.cases hHeads.1 (fun j => hTailBack j) i

/-- A realized profile with greatest rank has an inclusion-maximal mask. -/
theorem maximal_profile_of_rank_bound {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (p : Fin d → Option Nat) (hp : Profile R x p)
    (hRank : ∀ q, Profile R x q → infiniteRank d q ≤ infiniteRank d p) :
    MaximalProfile R x p := by
  refine ⟨hp,?_⟩
  intro q hq hpq
  exact extends_reverse_of_rank_le d p q hpq (hRank q hq)

/-- A genuine target retaining a globally maximal source rank has exactly
that rank and is itself maximal. The two dimensions may differ. -/
theorem global_rank_transport {ι : Type u}
    (d : ι → Nat) (R : ι → Nat → Nat → Prop)
    (x : (a : ι) → Nat → Fin (d a) → Nat)
    (a b : ι) (p : Fin (d a) → Option Nat)
    (q : Fin (d b) → Option Nat)
    (hp : Profile (R a) (x a) p)
    (hGlobal : ∀ c (r : Fin (d c) → Option Nat),
      Profile (R c) (x c) r →
        infiniteRank (d c) r ≤ infiniteRank (d a) p)
    (hq : Profile (R b) (x b) q)
    (hRetain : infiniteRank (d a) p ≤ infiniteRank (d b) q) :
    MaximalProfile (R a) (x a) p ∧
      MaximalProfile (R b) (x b) q ∧
      infiniteRank (d b) q = infiniteRank (d a) p ∧
      ∀ c (r : Fin (d c) → Option Nat),
        Profile (R c) (x c) r →
          infiniteRank (d c) r ≤ infiniteRank (d b) q := by
  have hEqual : infiniteRank (d b) q = infiniteRank (d a) p :=
    Nat.le_antisymm (hGlobal b q hq) hRetain
  have hTargetGlobal : ∀ c (r : Fin (d c) → Option Nat),
      Profile (R c) (x c) r →
        infiniteRank (d c) r ≤ infiniteRank (d b) q := by
    intro c r hr
    exact Nat.le_trans (hGlobal c r hr) hRetain
  exact ⟨maximal_profile_of_rank_bound (R a) (x a) p hp (hGlobal a),
    maximal_profile_of_rank_bound (R b) (x b) q hq (hTargetGlobal b),
    hEqual,hTargetGlobal⟩

#print axioms extends_reverse_of_rank_le
#print axioms maximal_profile_of_rank_bound
#print axioms global_rank_transport
end N152CarrySeparation.CarrySwitchGlobalRankTransport
