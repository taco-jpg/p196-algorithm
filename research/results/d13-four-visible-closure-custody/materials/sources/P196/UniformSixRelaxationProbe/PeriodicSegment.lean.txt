import Init.Omega

namespace UniformSixRelaxationProbe.PeriodicSegment

universe u
variable {α : Type u}

/-- Repeat the half-open segment `[a,a+L)`. The closing state is supplied separately. -/
def repeatSegment (f : Nat → α) (a L t : Nat) : α :=
  f (a + t % L)

theorem repeat_periodic (f : Nat → α) (a L t : Nat) :
    repeatSegment f a L (t + L) = repeatSegment f a L t := by
  simp [repeatSegment]

/-- An offset reaching the closing endpoint uses its exact equality with the start. -/
theorem repeat_offset (f : Nat → α) (a L t h : Nat)
    (hend : f (a + L) = f a) (hbound : t % L + h ≤ L) :
    repeatSegment f a L (t + h) = f (a + (t % L + h)) := by
  unfold repeatSegment
  rw [← Nat.mod_add_mod t L h]
  by_cases he : t % L + h = L
  · rw [he, Nat.mod_self, Nat.add_zero]
    exact hend.symm
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem repeat_next (f : Nat → α) (a L t : Nat)
    (hL : 0 < L) (hend : f (a + L) = f a) :
    repeatSegment f a L (t + 1) = f (a + t % L + 1) := by
  have hb := Nat.mod_lt t hL
  simpa [Nat.add_assoc] using repeat_offset f a L t 1 hend (by omega)

/-- Repetition preserves every observed phase when the observed period divides L. -/
theorem phase_preserved (a L p t : Nat) (hp : p ∣ L) :
    (a + t % L) % p = (a + t) % p := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hp, ← Nat.add_mod]

/-- At an even relative position, an even-length segment contains both future cells. -/
theorem even_two_offset_bound (L t : Nat) (hL : 0 < L)
    (heven : 2 ∣ L) (ht : t % 2 = 0) :
    t % L + 2 ≤ L := by
  have hb := Nat.mod_lt t hL
  have hm : t % L % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ heven, ht]
  have hmod : L % 2 = 0 := Nat.mod_eq_zero_of_dvd heven
  omega

theorem repeat_next_two (f : Nat → α) (a L t : Nat)
    (hL : 0 < L) (hend : f (a + L) = f a)
    (heven : 2 ∣ L) (ht : t % 2 = 0) :
    repeatSegment f a L (t + 2) = f (a + t % L + 2) := by
  simpa [Nat.add_assoc] using
    repeat_offset f a L t 2 hend (even_two_offset_bound L t hL heven ht)

/-- A local state constraint with a periodic clock is retained at every repeated time. -/
theorem repeat_states (f : Nat → α) (P : Nat → α → Prop)
    (a L p : Nat) (hL : 0 < L) (hp : p ∣ L)
    (hstates : ∀ r, r < L → P ((a + r) % p) (f (a + r))) :
    ∀ t, P ((a + t) % p) (repeatSegment f a L t) := by
  intro t
  change P ((a + t) % p) (f (a + t % L))
  rw [← phase_preserved a L p t hp]
  exact hstates (t % L) (Nat.mod_lt t hL)

/-- Every original edge is preserved, including the actual repeated endpoint. -/
theorem repeat_edges (f : Nat → α) (R : Nat → α → α → Prop)
    (a L p : Nat) (hL : 0 < L) (hp : p ∣ L)
    (hend : f (a + L) = f a)
    (hedges : ∀ r, r < L →
      R ((a + r) % p) (f (a + r)) (f (a + r + 1))) :
    ∀ t, R ((a + t) % p)
      (repeatSegment f a L t) (repeatSegment f a L (t + 1)) := by
  intro t
  rw [repeat_next f a L t hL hend]
  change R ((a + t) % p) (f (a + t % L)) (f (a + t % L + 1))
  rw [← phase_preserved a L p t hp]
  exact hedges (t % L) (Nat.mod_lt t hL)

/-- At odd absolute cuts, all three-row odd guards stay inside one copied segment. -/
theorem repeat_odd_guards (f : Nat → α) (G : Nat → α → α → α → Prop)
    (a L p : Nat) (hL : 0 < L) (hp : p ∣ L)
    (ha : a % 2 = 1) (heven : 2 ∣ L)
    (hend : f (a + L) = f a)
    (hguards : ∀ r, r + 2 ≤ L → (a + r) % 2 = 1 →
      G ((a + r) % p) (f (a + r)) (f (a + r + 1)) (f (a + r + 2))) :
    ∀ t, (a + t) % 2 = 1 →
      G ((a + t) % p) (repeatSegment f a L t)
        (repeatSegment f a L (t + 1)) (repeatSegment f a L (t + 2)) := by
  intro t ht
  have ht0 : t % 2 = 0 := by omega
  have hr : (a + t % L) % 2 = 1 := by
    rw [phase_preserved a L 2 t heven]
    exact ht
  have hb := even_two_offset_bound L t hL heven ht0
  rw [repeat_next f a L t hL hend,
    repeat_next_two f a L t hL hend heven ht0]
  change G ((a + t) % p) (f (a + t % L))
    (f (a + t % L + 1)) (f (a + t % L + 2))
  rw [← phase_preserved a L p t hp]
  exact hguards (t % L) hb hr

/-- A finite coherent segment with one matched endpoint has an exact periodic lift. -/
theorem periodic_extension (f : Nat → α)
    (P : Nat → α → Prop) (R : Nat → α → α → Prop)
    (G : Nat → α → α → α → Prop)
    (a L p : Nat) (hL : 0 < L) (hp : p ∣ L)
    (ha : a % 2 = 1) (heven : 2 ∣ L)
    (hend : f (a + L) = f a)
    (hstates : ∀ r, r < L → P ((a + r) % p) (f (a + r)))
    (hedges : ∀ r, r < L →
      R ((a + r) % p) (f (a + r)) (f (a + r + 1)))
    (hguards : ∀ r, r + 2 ≤ L → (a + r) % 2 = 1 →
      G ((a + r) % p) (f (a + r)) (f (a + r + 1)) (f (a + r + 2))) :
    ∃ g : Nat → α,
      (∀ t, g (t + L) = g t) ∧
      (∀ t, P ((a + t) % p) (g t)) ∧
      (∀ t, R ((a + t) % p) (g t) (g (t + 1))) ∧
      (∀ t, (a + t) % 2 = 1 →
        G ((a + t) % p) (g t) (g (t + 1)) (g (t + 2))) := by
  refine ⟨repeatSegment f a L, ?_, ?_, ?_, ?_⟩
  · exact repeat_periodic f a L
  · exact repeat_states f P a L p hL hp hstates
  · exact repeat_edges f R a L p hL hp hend hedges
  · exact repeat_odd_guards f G a L p hL hp ha heven hend hguards

#print axioms repeat_periodic
#print axioms repeat_offset
#print axioms repeat_next
#print axioms phase_preserved
#print axioms even_two_offset_bound
#print axioms repeat_next_two
#print axioms repeat_states
#print axioms repeat_edges
#print axioms repeat_odd_guards
#print axioms periodic_extension

end UniformSixRelaxationProbe.PeriodicSegment
