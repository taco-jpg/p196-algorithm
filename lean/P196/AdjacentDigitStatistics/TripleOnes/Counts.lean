import P196.AdjacentDigitStatistics.TripleOnes.Repetition

/-! Exact counting by a duplicate-free exhaustive enumeration of actual histories. -/

namespace P196.PaperTripleOnes

def carryHistories (k : Nat) : List (List Bool) :=
  (F1.allWords (2 * k)).map encode

theorem mem_carryHistories (k : Nat) (cs : List Bool) :
    cs ∈ carryHistories k ↔ Run (schedule 4 k) 18 cs 18 := by
  rw [repeated_loop_encoding]
  constructor
  · intro h
    obtain ⟨bs,hbs,he⟩ := List.mem_map.mp h
    exact ⟨bs,F1.mem_allWords_length _ _ hbs,he.symm⟩
  · rintro ⟨bs,hlen,hcs⟩
    apply List.mem_map.mpr
    exact ⟨bs,by simpa only [hlen] using F1.mem_allWords bs,hcs.symm⟩

theorem carryHistories_nodup (k : Nat) : (carryHistories k).Nodup := by
  exact List.Pairwise.map encode (fun _ _ h he => h (encode_injective he))
    (F1.nodup_allWords (2 * k))

theorem carryHistories_length (k : Nat) : (carryHistories k).length = 4 ^ k := by
  simp only [carryHistories,List.length_map,F1.length_allWords]
  rw [Nat.pow_mul]

/-- A finite history records the initial coefficient and every guessed high carry.
The coefficient itinerary is uniquely determined by `carry_step_check`. -/
def ClosedHistory (r k : Nat) (h : Nat × List Bool) : Prop :=
  1 ≤ h.1 ∧ h.1 ≤ 18 ∧ Run (schedule r k) h.1 h.2 h.1

theorem closed_history_iff (r k x : Nat) (hk : 0 < k) (cs : List Bool) :
    ClosedHistory r k (x,cs) ↔
      r = 4 ∧ x = 18 ∧ Run (schedule 4 k) 18 cs 18 := by
  change (1 ≤ x ∧ x ≤ 18 ∧ Run (schedule r k) x cs x) ↔ _
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨hr,hx⟩ := closed_schedule_parameters r k hk h
    subst r
    subst x
    exact ⟨rfl,rfl,h⟩
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨by decide,by decide,h⟩

def histories (r k : Nat) : List (Nat × List Bool) :=
  if r = 4 then (carryHistories k).map (fun cs => (18,cs)) else []

/-- Exhaustiveness concerns actual transducer histories, including their carry multiplicity. -/
theorem mem_histories (r k : Nat) (hk : 0 < k) (h : Nat × List Bool) :
    h ∈ histories r k ↔ ClosedHistory r k h := by
  rcases h with ⟨x,cs⟩
  rw [closed_history_iff r k x hk cs]
  by_cases hr : r = 4
  · subst r
    simp [histories,List.mem_map,Prod.mk.injEq,mem_carryHistories,eq_comm]
    exact and_comm
  · simp [histories,hr]

theorem histories_nodup (r k : Nat) : (histories r k).Nodup := by
  by_cases hr : r = 4
  · simp only [histories,hr,if_pos rfl]
    exact List.Pairwise.map (fun cs => (18,cs))
      (fun _ _ h he => h (Prod.mk.inj he).2) (carryHistories_nodup k)
  · simp [histories,hr]

theorem histories_length (r k : Nat) :
    (histories r k).length = if r = 4 then 4 ^ k else 0 := by
  by_cases hr : r = 4 <;> simp [histories,hr,carryHistories_length]

/-- The paper's all-run-length, all-repetition existence classification. -/
theorem closed_history_exists_iff (r k : Nat) (hk : 0 < k) :
    (∃ h : Nat × List Bool, ClosedHistory r k h) ↔ r = 4 := by
  constructor
  · rintro ⟨⟨x,cs⟩,h⟩
    exact ((closed_history_iff r k x hk cs).mp h).1
  · rintro rfl
    let bs := List.replicate (2 * k) false
    refine ⟨(18,encode bs),?_⟩
    change 1 ≤ 18 ∧ 18 ≤ 18 ∧ Run (schedule 4 k) 18 (encode bs) 18
    refine ⟨by decide,by decide,?_⟩
    exact (repeated_loop_encoding k (encode bs)).mpr ⟨bs,by simp [bs],rfl⟩

/-- A complete, duplicate-free enumeration proves the exact `4^k` count,
and zero histories at every other zero-run length. -/
theorem exact_history_count (r k : Nat) (hk : 0 < k) :
    (histories r k).Nodup ∧
      (∀ h, h ∈ histories r k ↔ ClosedHistory r k h) ∧
      (histories r k).length = if r = 4 then 4 ^ k else 0 :=
  ⟨histories_nodup r k,mem_histories r k hk,histories_length r k⟩

end P196.PaperTripleOnes
