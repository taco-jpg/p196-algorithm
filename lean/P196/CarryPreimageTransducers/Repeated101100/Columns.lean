import P196.CarryPreimageTransducers.Repeated101100.Rotation

/-! Complete bridges to the pre-existing canonical-root TStep column,
including the actual source coefficient itinerary and each high carry. -/

namespace P196.PaperRepeated101100

open PaperRootRun

theorem run_canonical_column (b : Nat) {gs cs : List Bool} {x : Nat}
    (hp : 0 < gs.length) (h : Run b gs x cs x) :
    CanonicalRootColumn b gs.length (fun t => gs.getD t false) (trajectory b gs x cs) := by
  refine ⟨hp,?_,?_,?_⟩
  · intro t ht
    exact (trajectory_steps h t ht).1
  · simpa only [trajectory_zero] using trajectory_final h
  · intro t ht
    exact carry_step_root (trajectory_steps h t ht)

/-- Every pointwise actual carry path is recovered with its original
coefficients, not just with the same endpoints. -/
theorem run_of_pointwise (b : Nat) (gs : List Bool) (x : Nat → Nat)
    (hs : ∀ t, t < gs.length → ∃ c,
      CarryStep b (gs.getD t false) (x t) c (x (t+1))) :
    ∃ cs, Run b gs (x 0) cs (x gs.length) ∧
      ∀ t, t ≤ gs.length → trajectory b gs (x 0) cs t=x t := by
  induction gs generalizing x with
  | nil =>
    refine ⟨[],rfl,?_⟩
    intro t ht
    have he : t=0 := by simpa using ht
    subst t
    rfl
  | cons g gs ih =>
    obtain ⟨c,hc⟩ := hs 0 (by simp)
    have he : x 1=next b g (x 0) c := ((carry_step_iff _ _ _ _ _).mp hc).2.2.2
    obtain ⟨cs,hr,hvalue⟩ := ih (fun t => x (t+1)) (by
      intro t ht
      exact hs (t+1) (by simpa using ht))
    refine ⟨c::cs,?_,?_⟩
    · change CarryStep b g (x 0) c (next b g (x 0) c) ∧
        Run b gs (next b g (x 0) c) cs (x (gs.length+1))
      exact ⟨by rwa [← he],by simpa only [he] using hr⟩
    · intro t ht
      cases t with
      | zero => rfl
      | succ t =>
        change trajectory b gs (next b g (x 0) c) cs t=x (t+1)
        rw [← he]
        exact hvalue t (by simpa using ht)

/-- The stronger converse retains a specified carry word exactly. -/
theorem run_of_carry_path (b : Nat) (gs cs : List Bool) (x : Nat → Nat)
    (hlen : cs.length=gs.length)
    (hs : ∀ t, t < gs.length →
      CarryStep b (gs.getD t false) (x t) (cs.getD t false) (x (t+1))) :
    Run b gs (x 0) cs (x gs.length) ∧
      ∀ t, t ≤ gs.length → trajectory b gs (x 0) cs t=x t := by
  induction gs generalizing x cs with
  | nil =>
    have he : cs=[] := List.length_eq_zero_iff.mp hlen
    subst cs
    refine ⟨rfl,?_⟩
    intro t ht
    have he : t=0 := by simpa using ht
    subst t
    rfl
  | cons g gs ih => cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hc := hs 0 (by simp)
      have he : x 1=next b g (x 0) c := ((carry_step_iff _ _ _ _ _).mp hc).2.2.2
      obtain ⟨hr,hvalue⟩ := ih cs (fun t => x (t+1)) (by simpa using hlen) (by
        intro t ht
        exact hs (t+1) (by simpa using ht))
      refine ⟨?_,?_⟩
      · change CarryStep b g (x 0) c (next b g (x 0) c) ∧
          Run b gs (next b g (x 0) c) cs (x (gs.length+1))
        exact ⟨by rwa [← he],by simpa only [he] using hr⟩
      · intro t ht
        cases t with
        | zero => rfl
        | succ t =>
          change trajectory b gs (next b g (x 0) c) cs t=x (t+1)
          rw [← he]
          exact hvalue t (by simpa using ht)

theorem canonical_column_has_history (b : Nat) {gs : List Bool} {x : Nat → Nat}
    (h : CanonicalRootColumn b gs.length (fun t => gs.getD t false) x) :
    ∃ cs, Run b gs (x 0) cs (x 0) ∧
      ∀ t, t ≤ gs.length → trajectory b gs (x 0) cs t=x t := by
  obtain ⟨cs,hr,hvalue⟩ := run_of_pointwise b gs x (by
    intro t ht
    have hx : x t ≤ 2*b-2 := h.coefficients t ht
    have hy : x (t+1) ≤ 2*b-2 := by
      by_cases hi : t+1 < gs.length
      · exact h.coefficients (t+1) hi
      · have he : t+1=gs.length := by omega
        rw [he,h.closed]
        exact h.coefficients 0 h.positivePeriod
    exact root_step_has_carry hx hy (h.steps t ht))
  rw [h.closed] at hr
  exact ⟨cs,hr,hvalue⟩

/-- Every original positive source column is present in the counted list,
and its entire coefficient word is preserved. -/
theorem canonical_column_counted (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (x : Nat → Nat) (hx : 0 < x 0)
    (h : CanonicalRootColumn b (6*k) (fun t => (rotatedSchedule k phase).getD t false) x) :
    ∃ a, a ∈ rotatedHistories b k phase ∧ a.1=x 0 ∧
      ∀ t, t ≤ 6*k → trajectory b (rotatedSchedule k phase) a.1 a.2 t=x t := by
  have hc : CanonicalRootColumn b (rotatedSchedule k phase).length
      (fun t => (rotatedSchedule k phase).getD t false) x := by
    simpa only [rotatedSchedule_length] using h
  obtain ⟨cs,hr,hvalue⟩ := canonical_column_has_history b hc
  refine ⟨(x 0,cs),(mem_rotatedHistories b k phase hb hk _).mpr ⟨hx,hr⟩,rfl,?_⟩
  intro t ht
  exact hvalue t (by rwa [rotatedSchedule_length])

/-- Exhaustiveness also holds for a prescribed actual carry history. Both
its initial coefficient and every carry bit occur unchanged in the count. -/
theorem carry_path_counted (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (x : Nat → Nat) (cs : List Bool) (hlen : cs.length=6*k)
    (hx : 0 < x 0) (hclose : x (6*k)=x 0)
    (hs : ∀ t, t < 6*k → CarryStep b ((rotatedSchedule k phase).getD t false)
      (x t) (cs.getD t false) (x (t+1))) :
    (x 0,cs) ∈ rotatedHistories b k phase ∧
      ∀ t, t ≤ 6*k → trajectory b (rotatedSchedule k phase) (x 0) cs t=x t := by
  obtain ⟨hr,hvalue⟩ := run_of_carry_path b (rotatedSchedule k phase) cs x
    (by rwa [rotatedSchedule_length]) (by
      intro t ht
      exact hs t (by rwa [rotatedSchedule_length] at ht))
  rw [rotatedSchedule_length,hclose] at hr
  refine ⟨(mem_rotatedHistories b k phase hb hk _).mpr ⟨hx,hr⟩,?_⟩
  intro t ht
  exact hvalue t (by rwa [rotatedSchedule_length])

/-- Conversely each counted object gives an actual canonical column and
retains its exact guessed carry at every time. -/
theorem counted_canonical_column (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (a : Nat × List Bool) (ha : a ∈ rotatedHistories b k phase) :
    0 < trajectory b (rotatedSchedule k phase) a.1 a.2 0 ∧
    CanonicalRootColumn b (6*k) (fun t => (rotatedSchedule k phase).getD t false)
      (trajectory b (rotatedSchedule k phase) a.1 a.2) ∧
    ∀ t, t < 6*k → CarryStep b ((rotatedSchedule k phase).getD t false)
      (trajectory b (rotatedSchedule k phase) a.1 a.2 t) (a.2.getD t false)
      (trajectory b (rotatedSchedule k phase) a.1 a.2 (t+1)) := by
  obtain ⟨hp,hr⟩ := (mem_rotatedHistories b k phase hb hk a).mp ha
  have hlen : 0 < (rotatedSchedule k phase).length := by rw [rotatedSchedule_length]; omega
  refine ⟨by simpa only [trajectory_zero] using hp,?_,?_⟩
  · simpa only [rotatedSchedule_length] using run_canonical_column b hlen hr
  · intro t ht
    exact trajectory_steps hr t (by rwa [rotatedSchedule_length])

theorem canonical_column_exists_iff (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k) :
    (∃ x : Nat → Nat, 0 < x 0 ∧
      CanonicalRootColumn b (6*k) (fun t => (rotatedSchedule k phase).getD t false) x) ↔
    Allowed b := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,ha,_,_⟩ := canonical_column_counted b k phase hb hk x hx h
    exact (rotated_history_exists_iff b k phase hb hk).mp
      ⟨a,(mem_rotatedHistories b k phase hb hk a).mp ha⟩
  · intro ha
    obtain ⟨a,hh⟩ := (rotated_history_exists_iff b k phase hb hk).mpr ha
    have h := counted_canonical_column b k phase hb hk a
      ((mem_rotatedHistories b k phase hb hk a).mpr hh)
    exact ⟨trajectory b (rotatedSchedule k phase) a.1 a.2,h.1,h.2.1⟩

/-- The source semantics itself forces the printed, phase-shifted coefficient
itinerary; the proof has not assumed a primitive coefficient period. -/
theorem canonical_column_coefficients (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (x : Nat → Nat) (hx : 0 < x 0)
    (h : CanonicalRootColumn b (6*k) (fun t => (rotatedSchedule k phase).getD t false) x) :
    Allowed b ∧ ∀ t, t < 6*k → x t=(coefficients b).getD ((phase+t)%6) 0 := by
  obtain ⟨a,ha,_,hvalue⟩ := canonical_column_counted b k phase hb hk x hx h
  obtain ⟨hbase,hcoeff⟩ := rotated_history_coefficients b k phase hb hk a
    ((mem_rotatedHistories b k phase hb hk a).mp ha)
  refine ⟨hbase,?_⟩
  intro t ht
  rw [← hvalue t (by omega)]
  exact hcoeff t ht

theorem canonical_six_periodic (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (x : Nat → Nat) (hx : 0 < x 0)
    (h : CanonicalRootColumn b (6*k) (fun t => (rotatedSchedule k phase).getD t false) x)
    (t : Nat) (ht : t < 6*k) : x ((t+6)%(6*k))=x t := by
  have hc := (canonical_column_coefficients b k phase hb hk x hx h).2
  rw [hc _ (Nat.mod_lt _ (Nat.mul_pos (by decide) hk)),hc t ht]
  congr 1
  have hdiv : 6 ∣ 6*k := ⟨k,rfl⟩
  rw [Nat.add_mod,Nat.mod_mod_of_dvd _ hdiv]
  have he : (t+6)%6=t%6 := by omega
  rw [he,← Nat.add_mod]

/-- The earlier period-six note is the k=1 specialization, including all
six phases and the exact four full carry assignments in every allowed base. -/
theorem primitive_root_count (b phase : Nat) (hb : 2 ≤ b) :
    (rotatedHistories b 1 phase).Nodup ∧
      (∀ h, h ∈ rotatedHistories b 1 phase ↔ ClosedHistory b (rotatedSchedule 1 phase) h) ∧
      (rotatedHistories b 1 phase).length = if Allowed b then 4 else 0 := by
  simpa using exact_rotated_history_count b 1 phase hb (by decide)

end P196.PaperRepeated101100
