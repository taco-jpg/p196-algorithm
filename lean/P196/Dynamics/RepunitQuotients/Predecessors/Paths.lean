import P196.Dynamics.RepunitQuotients.Predecessors.Certificates

/-! Checked inverse certificates exclude every genuine predecessor chain. -/

namespace PaperX07Predecessors

theorem precedes_doubling_iff (r : Prefix) :
    Precedes r doubling ↔ r = doublingPredecessor := by
  constructor
  · rintro ⟨hr,g,b,hw⟩
    have hm := window_in_previous r doubling g b hr hw
    cases g with
    | false => simpa only [previous_doubling_false,List.mem_singleton] using hm
    | true => simp only [previous_doubling_true,List.not_mem_nil] at hm
  · rintro rfl
    decide +kernel

theorem no_precedes_doubling_predecessor (r : Prefix) :
    ¬ Precedes r doublingPredecessor := by
  rintro ⟨hr,g,b,hw⟩
  have hm := window_in_previous r doublingPredecessor g b hr hw
  cases g with
  | false => simp only [previous_doubling_predecessor_false,List.not_mem_nil] at hm
  | true => simp only [previous_doubling_predecessor_true,List.not_mem_nil] at hm

theorem no_two_predecessors_doubling (r s : Prefix)
    (h0 : Precedes r s) (h1 : Precedes s doubling) : False := by
  have he := (precedes_doubling_iff s).mp h1
  rw [he] at h0
  exact no_precedes_doubling_predecessor r h0

theorem precedes_layer_member (r s : Prefix) (targets : List Prefix)
    (hr : Precedes r s) (hs : s ∈ targets) : r ∈ previousLayer targets := by
  unfold previousLayer
  apply (mem_erase r _).mpr
  apply List.mem_flatMap.mpr
  refine ⟨s,hs,?_⟩
  obtain ⟨hv,g,b,hw⟩ := hr
  have hm := window_in_previous r s g b hv hw
  apply List.mem_append.mpr
  cases g with
  | false => exact Or.inl hm
  | true => exact Or.inr hm

def PrefixPath : Nat → Prefix → Prefix → Prop
  | 0, r, s => r = s
  | n + 1, r, s => ∃ u, Precedes r u ∧ PrefixPath n u s

theorem path_into_layers (n : Nat) (r s : Prefix)
    (hp : PrefixPath n r s) (hs : s ∈ shortCandidates) : r ∈ layers n := by
  induction n generalizing r with
  | zero => change r = s at hp; simpa [layers,hp] using hs
  | succ n ih =>
    obtain ⟨u,hu,hrest⟩ := hp
    exact precedes_layer_member r u (layers n) hu (ih u hrest)

theorem no_thirteen_to_short_candidates (r s : Prefix) (hs : s ∈ shortCandidates) :
    ¬ PrefixPath 13 r s := by
  intro hp
  have hm := path_into_layers 13 r s hp hs
  simp only [layers_thirteen_empty,List.not_mem_nil] at hm

theorem sequence_path (n : Nat) (f : Nat → Prefix)
    (hs : ∀ t, t < n → Precedes (f t) (f (t+1))) :
    PrefixPath n (f 0) (f n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    refine ⟨f 1,hs 0 (by omega),?_⟩
    exact ih (fun t => f (t+1)) (fun t ht => hs (t+1) (by omega))

/-- Every thirteen-step sequence of actual window predecessors misses
all necessary short-return target prefixes. No supplied finite-set invariant
or assumed inverse completeness is part of the hypotheses. -/
theorem no_thirteen_prefix_sequence (f : Nat → Prefix)
    (hs : ∀ t, t < 13 → Precedes (f t) (f (t+1))) :
    f 13 ∉ shortCandidates := by
  intro ht
  exact no_thirteen_to_short_candidates (f 0) (f 13) ht (sequence_path 13 f hs)

#print axioms window_in_previous
#print axioms precedes_doubling_iff
#print axioms no_two_predecessors_doubling
#print axioms exact_layer_sizes
#print axioms layers_thirteen_empty
#print axioms no_thirteen_to_short_candidates
#print axioms no_thirteen_prefix_sequence

end PaperX07Predecessors
