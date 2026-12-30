import P196.Automata.RootLanguages.RootRun.Schedules

/-! Cyclic re-rooting, including factors that cross the period boundary. -/
namespace P196.PaperRootRun

theorem CanonicalRootColumn.periodic_step {b p : Nat} {g : Nat → Bool}
    {x : Nat → Nat} (h : CanonicalRootColumn b p g x) (t : Nat) :
    RootStep b (g (t % p)) (x (t % p)) (x ((t + 1) % p)) := by
  have hp := h.positivePeriod
  have ht : t % p < p := Nat.mod_lt t hp
  have hs := h.steps (t % p) ht
  have hm : (t + 1) % p = (t % p + 1) % p := by
    simp only [Nat.add_mod, Nat.mod_mod]
  rw [hm]
  by_cases he : t % p + 1 = p
  · rw [he, Nat.mod_self]
    simpa [he, h.closed] using hs
  · rw [Nat.mod_eq_of_lt (show t % p + 1 < p by omega)]
    exact hs

theorem CanonicalRootColumn.cyclic_prefix_bound {b p : Nat} {g : Nat → Bool}
    {x : Nat → Nat} (h : CanonicalRootColumn b p g x) (hb : 2 ≤ b)
    (r s : Nat) (hr : 1 ≤ r)
    (hg0 : g (s % p) = true) (hg1 : g ((s + 1) % p) = true)
    (hgz : ∀ j, j < r → g ((s + (j + 2)) % p) = false)
    (hgl : g ((s + (r + 2)) % p) = true) : b ≤ 2 ^ (r + 1) := by
  apply root_prefix_bound b r hb hr (fun j => x ((s + j) % p))
  · simpa using h.coefficients (s % p) (Nat.mod_lt s h.positivePeriod)
  · simpa [hg0] using h.periodic_step s
  · simpa [hg1, Nat.add_assoc] using h.periodic_step (s + 1)
  · intro j hj
    simpa [hgz j hj, Nat.add_assoc] using h.periodic_step (s + (j + 2))
  · simpa [hgl, Nat.add_assoc] using h.periodic_step (s + (r + 2))

def CyclicFactor (p : Nat) (g : Nat → Bool) (s : Nat) (w : List Bool) : Prop :=
  ∀ j, j < w.length → g ((s + j) % p) = w.getD j false

theorem no_cyclic_1101 {p : Nat} {g : Nat → Bool} {x : Nat → Nat}
    (h : CanonicalRootColumn 10 p g x) (s : Nat) :
    ¬ CyclicFactor p g s [true,true,false,true] := by
  intro hf
  have h0 : g (s % p) = true := by simpa using hf 0 (by decide)
  have h1 : g ((s + 1) % p) = true := by simpa using hf 1 (by decide)
  have hz : ∀ j, j < 1 → g ((s + (j + 2)) % p) = false := by
    intro j hj
    have he : j = 0 := by omega
    subst j
    simpa using hf 2 (by decide)
  have hl : g ((s + (1 + 2)) % p) = true := by simpa using hf 3 (by decide)
  have hb := h.cyclic_prefix_bound (by decide) 1 s (by decide) h0 h1 hz hl
  contradiction

theorem no_cyclic_11001 {p : Nat} {g : Nat → Bool} {x : Nat → Nat}
    (h : CanonicalRootColumn 10 p g x) (s : Nat) :
    ¬ CyclicFactor p g s [true,true,false,false,true] := by
  intro hf
  have h0 : g (s % p) = true := by simpa using hf 0 (by decide)
  have h1 : g ((s + 1) % p) = true := by simpa using hf 1 (by decide)
  have hz : ∀ j, j < 2 → g ((s + (j + 2)) % p) = false := by
    intro j hj
    have he : j = 0 ∨ j = 1 := by omega
    rcases he with he | he <;> subst j
    · simpa using hf 2 (by decide)
    · simpa using hf 3 (by decide)
  have hl : g ((s + (2 + 2)) % p) = true := by simpa using hf 4 (by decide)
  have hb := h.cyclic_prefix_bound (by decide) 2 s (by decide) h0 h1 hz hl
  contradiction

theorem decimal_cyclic_forbidden_factors {p : Nat} {g : Nat → Bool}
    {x : Nat → Nat} (h : CanonicalRootColumn 10 p g x) :
    ∀ s, ¬ CyclicFactor p g s [true,true,false,true] ∧
      ¬ CyclicFactor p g s [true,true,false,false,true] :=
  fun s => ⟨no_cyclic_1101 h s, no_cyclic_11001 h s⟩

#print axioms CanonicalRootColumn.periodic_step
#print axioms CanonicalRootColumn.cyclic_prefix_bound
#print axioms no_cyclic_1101
#print axioms no_cyclic_11001
#print axioms decimal_cyclic_forbidden_factors

end P196.PaperRootRun
