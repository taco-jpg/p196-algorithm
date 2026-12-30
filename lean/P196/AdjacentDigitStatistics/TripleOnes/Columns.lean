import P196.AdjacentDigitStatistics.TripleOnes.Counts

/-! The finite histories project to, and exhaust, the existing canonical-root column relation. -/

namespace P196.PaperTripleOnes

open PaperRootRun

def trajectory : List Bool → Nat → List Bool → Nat → Nat
  | _, x, _, 0 => x
  | g :: gs, x, c :: cs, t + 1 => trajectory gs (next g x c) cs t
  | _, x, _, _ + 1 => x

theorem trajectory_zero (gs : List Bool) (x : Nat) (cs : List Bool) :
    trajectory gs x cs 0 = x := by
  cases gs <;> cases cs <;> rfl

theorem trajectory_final {gs cs : List Bool} {x y : Nat} (h : Run gs x cs y) :
    trajectory gs x cs gs.length = y := by
  induction gs generalizing x cs with
  | nil =>
    cases cs with
    | nil => exact h
    | cons c cs => simp [Run] at h
  | cons g gs ih =>
    cases cs with
    | nil => simp [Run] at h
    | cons c cs =>
      obtain ⟨z,hz,hr⟩ := h
      have he := ((carry_step_check _ _ _ _).mp hz).2
      subst z
      exact ih hr

theorem trajectory_steps {gs cs : List Bool} {x y : Nat} (h : Run gs x cs y) :
    ∀ t, t < gs.length → CarryStep (gs.getD t false) (trajectory gs x cs t)
      (cs.getD t false) (trajectory gs x cs (t + 1)) := by
  induction gs generalizing x cs with
  | nil => intro t ht; simp at ht
  | cons g gs ih =>
    cases cs with
    | nil => simp [Run] at h
    | cons c cs =>
      obtain ⟨z,hz,hr⟩ := h
      have he := ((carry_step_check _ _ _ _).mp hz).2
      subst z
      intro t ht
      cases t with
      | zero => simpa [trajectory] using hz
      | succ t => exact ih hr t (by simpa using ht)

/-- Every counted carry word supplies a bounded, time-closed column of the existing transducer. -/
theorem run_canonical_column {gs cs : List Bool} {x : Nat}
    (hp : 0 < gs.length) (h : Run gs x cs x) :
    CanonicalRootColumn 10 gs.length (fun t => gs.getD t false) (trajectory gs x cs) := by
  refine ⟨hp,?_,?_,?_⟩
  · intro t ht
    exact (trajectory_steps h t ht).1
  · simpa only [trajectory_zero] using trajectory_final h
  · intro t ht
    exact carry_step_root (trajectory_steps h t ht)

theorem run_of_pointwise (gs : List Bool) (x : Nat → Nat)
    (h : ∀ t, t < gs.length → ∃ c, CarryStep (gs.getD t false) (x t) c (x (t + 1))) :
    ∃ cs, Run gs (x 0) cs (x gs.length) := by
  induction gs generalizing x with
  | nil => exact ⟨[],rfl⟩
  | cons g gs ih =>
    obtain ⟨c,hc⟩ := h 0 (by simp)
    obtain ⟨cs,hr⟩ := ih (fun t => x (t + 1)) (by
      intro t ht
      exact h (t + 1) (by simpa using ht))
    exact ⟨c :: cs,x 1,hc,hr⟩

/-- No canonical column is omitted by retaining the actual guessed high carries. -/
theorem canonical_column_has_history {gs : List Bool} {x : Nat → Nat}
    (h : CanonicalRootColumn 10 gs.length (fun t => gs.getD t false) x) :
    ∃ cs, Run gs (x 0) cs (x 0) := by
  obtain ⟨cs,hcs⟩ := run_of_pointwise gs x (by
    intro t ht
    have hx : x t ≤ 18 := h.coefficients t ht
    have hy : x (t + 1) ≤ 18 := by
      by_cases hi : t + 1 < gs.length
      · exact h.coefficients (t + 1) hi
      · have he : t + 1 = gs.length := by omega
        rw [he,h.closed]
        exact h.coefficients 0 h.positivePeriod
    exact root_step_has_carry hx hy (h.steps t ht))
  rw [h.closed] at hcs
  exact ⟨cs,hcs⟩

/-- The source's existence statement in the repository's original canonical-column semantics. -/
theorem canonical_column_exists_iff (r k : Nat) (hk : 0 < k) :
    (∃ x : Nat → Nat, CanonicalRootColumn 10 (schedule r k).length
      (fun t => (schedule r k).getD t false) x) ↔ r = 4 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨cs,hcs⟩ := canonical_column_has_history hx
    exact (closed_schedule_parameters r k hk hcs).1
  · intro hr
    obtain ⟨⟨x,cs⟩,_,_,h⟩ := (closed_history_exists_iff r k hk).mpr hr
    have hp : 0 < (schedule r k).length := by
      rw [schedule_length]
      exact Nat.mul_pos (by omega) hk
    exact ⟨trajectory (schedule r k) x cs,run_canonical_column hp h⟩

/-- The enumeration retains the exact carry word while producing its canonical coefficient itinerary. -/
theorem enumerated_history_column (r k : Nat) (hk : 0 < k) (h : Nat × List Bool)
    (hh : h ∈ histories r k) :
    CanonicalRootColumn 10 (schedule r k).length
      (fun t => (schedule r k).getD t false) (trajectory (schedule r k) h.1 h.2) ∧
      ∀ t, t < (schedule r k).length →
        CarryStep ((schedule r k).getD t false) (trajectory (schedule r k) h.1 h.2 t)
          (h.2.getD t false) (trajectory (schedule r k) h.1 h.2 (t + 1)) := by
  have hc := (mem_histories r k hk h).mp hh
  have hp : 0 < (schedule r k).length := by
    rw [schedule_length]
    exact Nat.mul_pos (by omega) hk
  exact ⟨run_canonical_column hp hc.2.2,trajectory_steps hc.2.2⟩

/-- The four carry loops all have the exact coefficient itinerary printed in the source. -/
theorem loop_coefficient_itinerary : ∀ a b : Bool, ∀ t : Fin 8,
    trajectory (block 4) 18 (loopCarry a b) t.val =
      [18,9,10,1,2,4,9,18].getD t.val 0 := by
  decide +kernel

theorem history_carry_length (r k : Nat) (hk : 0 < k) (h : Nat × List Bool)
    (hh : h ∈ histories r k) : h.2.length = (r + 3) * k := by
  have hlen := run_length ((mem_histories r k hk h).mp hh).2.2
  rwa [schedule_length] at hlen

#print axioms carry_step_iff
#print axioms run_iff_eval
#print axioms three_steps_iff
#print axioms fifth_zero_impossible
#print axioms zeros_to_eighteen
#print axioms block_return_iff
#print axioms closed_schedule_parameters
#print axioms repeated_loop_encoding
#print axioms exact_history_count
#print axioms canonical_column_has_history
#print axioms canonical_column_exists_iff
#print axioms enumerated_history_column
#print axioms loop_coefficient_itinerary

end P196.PaperTripleOnes
