import P196.Certificates.Graphs.FiniteArithmetic.Finite

/-! Explicit bounded finite reachability. The bound follows from removal
of repeated states, rather than an assumed search cutoff. -/

namespace PaperFiniteArithmetic

def search {V : Type} [DecidableEq V] (vertices : List V) (e : V → V → Bool) :
    Nat → V → V → Bool
  | 0,s,t => decide (s=t)
  | k+1,s,t => decide (s=t) || vertices.any (fun v => e s v && search vertices e k v t)

theorem search_spec {V : Type} [DecidableEq V] (vertices : List V)
    (e : V → V → Bool) (k : Nat) (s t : V) :
    search vertices e k s t = true ↔
      ∃ vs, Chain (fun a b => e a b=true) s vs t ∧
        vs ⊆ vertices ∧ vs.length≤k := by
  induction k generalizing s with
  | zero =>
    simp only [search,decide_eq_true_eq]
    constructor
    · intro he
      exact ⟨[],he,by simp,by simp⟩
    · rintro ⟨vs,hc,_,hl⟩
      have he : vs=[] := List.eq_nil_of_length_eq_zero (by omega)
      simpa only [he,Chain] using hc
  | succ k ih =>
    simp only [search,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true]
    constructor
    · rintro (he | ⟨v,hv,he,hr⟩)
      · exact ⟨[],he,by simp,by simp⟩
      · obtain ⟨vs,hc,hs,hl⟩ := (ih v).mp hr
        refine ⟨v::vs,⟨he,hc⟩,?_,by simp only [List.length_cons]; omega⟩
        intro x hx
        rcases List.mem_cons.mp hx with h | h
        · simpa only [h] using hv
        · exact hs h
    · rintro ⟨vs,hc,hs,hl⟩
      cases vs with
      | nil => exact Or.inl hc
      | cons v vs =>
        apply Or.inr
        refine ⟨v,hs (by simp),hc.1,(ih v).mpr ⟨vs,hc.2,?_,?_⟩⟩
        · intro x hx
          exact hs (by simp [hx])
        · simp only [List.length_cons] at hl
          omega

theorem search_complete {V : Type} [DecidableEq V] (vertices : List V)
    (e : V → V → Bool) {s t : V} {vs : List V}
    (hc : Chain (fun a b => e a b=true) s vs t) (hv : s::vs ⊆ vertices) :
    search vertices e vertices.length s t=true := by
  obtain ⟨ws,hw,hs,hl⟩ := finite_path_bound vertices hc hv
  apply (search_spec vertices e vertices.length s t).mpr
  refine ⟨ws,hw,?_,by omega⟩
  intro x hx
  exact hs (by simp [hx])

theorem search_exact {V : Type} [DecidableEq V] (vertices : List V)
    (e : V → V → Bool) (s t : V) (hs : s ∈ vertices) :
    search vertices e vertices.length s t=true ↔
      ∃ vs, Chain (fun a b => e a b=true) s vs t ∧ s::vs ⊆ vertices := by
  constructor
  · intro h
    obtain ⟨vs,hc,hv,_⟩ := (search_spec vertices e vertices.length s t).mp h
    refine ⟨vs,hc,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with he | hx
    · simpa only [he] using hs
    · exact hv hx
  · rintro ⟨vs,hc,hv⟩
    exact search_complete vertices e hc hv

end PaperFiniteArithmetic
