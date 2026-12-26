import P196.Automata.RootLanguages.RootFactorBasis.Enumeration

/-! Exact substring minimality and the all-length factor theorem for
open root paths. The endpoint tests imply every proper factor is live. -/

namespace PaperRootFactorBasis

theorem ends_minimal (w : List Bool) (h : MinimalEnds w) : MinimalDead w := by
  refine ⟨h.1,?_⟩
  intro v hf hl
  obtain ⟨a,b,rfl⟩:=hf
  cases a with
  | nil =>
    simp only [List.nil_append] at h hl
    have hb : b≠[] := by
      intro hz
      simp only [hz,List.append_nil] at hl
      omega
    have hp : Live (v++b.dropLast) := by
      simpa only [List.dropLast_append_of_ne_nil hb] using h.2.1
    exact live_prefix v b.dropLast hp
  | cons c a =>
    have ht : Live ((a++v)++b) := by
      simpa only [List.cons_append,List.tail_cons] using h.2.2
    exact live_suffix a v (live_prefix (a++v) b ht)

theorem minimal_ends (w : List Bool) (h : MinimalDead w) : MinimalEnds w := by
  have hn : w≠[] := by
    rintro rfl
    exact h.1 live_nil
  have hp := List.length_pos_iff.mpr hn
  refine ⟨h.1,h.2 w.dropLast (List.dropLast_prefix w).isInfix ?_,
    h.2 w.tail (List.tail_suffix w).isInfix ?_⟩ <;>
    simp only [List.length_dropLast,List.length_tail] <;> omega

theorem minimal_ends_iff (w : List Bool) : MinimalEnds w ↔ MinimalDead w :=
  ⟨ends_minimal w,minimal_ends w⟩

theorem ends_path (b : Bool) (w : List Bool) (h : MinimalEnds (b::w)) :
    KillPath (start b) w := by
  have hw : w≠[] := by
    intro hz
    subst w
    have hs : ∀ c : Bool,Live [c] := by decide +kernel
    exact h.1 (hs b)
  apply last_kill_path _ _ (initial_certificate b).1
  unfold LastKill
  rw [start_pair_run,start_pair_run]
  refine ⟨?_,(live_iff_state w).mp h.2.2,?_⟩
  · apply Classical.byContradiction
    intro hn
    exact h.1 ((live_iff_state _).mpr hn)
  · change wordState (b::w.dropLast)≠0
    rw [←List.dropLast_cons_of_ne_nil hw]
    exact (live_iff_state _).mp h.2.1

theorem minimal_iff_basis (w : List Bool) : MinimalDead w ↔ w∈basis := by
  constructor
  · intro h
    have he := minimal_ends w h
    cases w with
    | nil => exact False.elim (h.1 live_nil)
    | cons b w =>
      have hd := (discovered_iff b w).mpr (ends_path b w he)
      exact exact_enumeration.mem_iff.mp hd
  · intro hw
    exact ends_minimal w (basis_minimal_ends w hw)

theorem minimal_length_bound (w : List Bool) (h : MinimalDead w) : w.length≤12 := by
  cases w with
  | nil => simp
  | cons b w =>
    have hp := ends_path b w (minimal_ends _ h)
    have hb := hp.rank_bound (initial_certificate b).1
    have hr := (rank_certificate _ (initial_certificate b).1).1
    simp only [List.length_cons]
    omega

theorem dead_contains_basis (w : List Bool) (h : ¬Live w) : ∃ v,v∈basis ∧ v<:+:w := by
  have general : ∀ n,∀ w : List Bool,w.length=n → ¬Live w → ∃ v,v∈basis ∧ v<:+:w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hl hd
      have hn : w≠[] := by rintro rfl; exact hd live_nil
      have hp := List.length_pos_iff.mpr hn
      by_cases hpre : Live w.dropLast
      · by_cases hsuf : Live w.tail
        · exact ⟨w,(minimal_iff_basis w).mp (ends_minimal w ⟨hd,hpre,hsuf⟩),List.infix_rfl⟩
        · obtain ⟨v,hv,hf⟩:=ih w.tail.length (by simp only [List.length_tail]; omega) w.tail rfl hsuf
          exact ⟨v,hv,hf.trans (List.tail_suffix w).isInfix⟩
      · obtain ⟨v,hv,hf⟩:=ih w.dropLast.length (by simp only [List.length_dropLast]; omega)
          w.dropLast rfl hpre
        exact ⟨v,hv,hf.trans (List.dropLast_prefix w).isInfix⟩
  exact general w.length w rfl h

theorem dead_iff_contains_basis (w : List Bool) :
    ¬Live w ↔ ∃ v,v∈basis ∧ v<:+:w := by
  constructor
  · exact dead_contains_basis w
  · rintro ⟨v,hv,hf⟩ hl
    exact ((minimal_iff_basis v).mpr hv).1 (live_factor v w hf hl)

theorem live_iff_avoids_basis (w : List Bool) :
    Live w ↔ ∀ v,v∈basis → ¬v<:+:w := by
  constructor
  · intro hl v hv hf
    exact ((minimal_iff_basis v).mpr hv).1 (live_factor v w hf hl)
  · intro h
    apply Classical.byContradiction
    intro hd
    obtain ⟨v,hv,hf⟩:=dead_contains_basis w hd
    exact h v hv hf

theorem basis_antichain (u v : List Bool) (hu : u∈basis) (hv : v∈basis)
    (hf : u<:+:v) : u=v := by
  have hm := (minimal_iff_basis v).mpr hv
  have hl := hf.length_le
  by_cases he : u.length=v.length
  · exact hf.eq_of_length he
  · exact False.elim (((minimal_iff_basis u).mpr hu).1 (hm.2 u hf (by omega)))

end PaperRootFactorBasis
