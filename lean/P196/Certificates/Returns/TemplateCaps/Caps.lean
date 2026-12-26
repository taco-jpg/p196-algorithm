import P196.DigitCarry.Centres.ThreeRun.Count

/-! The independent cap of every actual maximal constant run.  The unique
positive, reduced run decomposition prevents an arbitrary chosen splitting
of a constant word from changing the quotient. -/

namespace PaperTemplateCaps

open PaperThreeRun

noncomputable def maximalRuns (q : List Nat) : List Run :=
  Classical.choose (reduced_exists q)

theorem maximalRuns_spec (q : List Nat) :
    Reduced (maximalRuns q) ∧ expand (maximalRuns q) = q :=
  Classical.choose_spec (reduced_exists q)

theorem maximalRuns_eq (q : List Nat) (rs : List Run)
    (hr : Reduced rs) (he : expand rs = q) : maximalRuns q = rs :=
  reduced_unique _ _ (maximalRuns_spec q).1 hr ((maximalRuns_spec q).2.trans he.symm)

def capRuns (K : Nat) (rs : List Run) : List Run :=
  rs.map (fun r => (r.1, min r.2 K))

noncomputable def capDescription (K : Nat) (q : List Nat) : List Run :=
  capRuns K (maximalRuns q)

noncomputable def capWord (K : Nat) (q : List Nat) : List Nat :=
  expand (capDescription K q)

theorem capDescription_of_reduced (K : Nat) (q : List Nat) (rs : List Run)
    (hr : Reduced rs) (he : expand rs = q) :
    capDescription K q = rs.map (fun r => (r.1, min r.2 K)) := by
  rw [capDescription, maximalRuns_eq q rs hr he]
  rfl

theorem capRuns_expand_head (K : Nat) (rs : List Run)
    (hK : 0 < K) (hr : Reduced rs) :
    (expand (capRuns K rs)).head? = (expand rs).head? := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    rcases r with ⟨a,m⟩
    change (expand ((a, min m K) :: capRuns K rs)).head? =
      (expand ((a,m) :: rs)).head?
    rw [expand_head a (min m K) _ (by have hh := hr.1; omega),
      expand_head a m rs hr.1]

theorem capRuns_reduced (K : Nat) (rs : List Run)
    (hK : 0 < K) (hr : Reduced rs) : Reduced (capRuns K rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    rcases r with ⟨a,m⟩
    change 0 < min m K ∧ (expand (capRuns K rs)).head? ≠ some a ∧
      Reduced (capRuns K rs)
    refine ⟨by have hh := hr.1; omega, ?_, ih hr.2.2⟩
    rw [capRuns_expand_head K rs hK hr.2.2]
    exact hr.2.1

theorem capDescription_reduced (K : Nat) (q : List Nat) (hK : 0 < K) :
    Reduced (capDescription K q) :=
  capRuns_reduced K _ hK (maximalRuns_spec q).1

theorem maximalRuns_capWord (K : Nat) (q : List Nat) (hK : 0 < K) :
    maximalRuns (capWord K q) = capDescription K q :=
  maximalRuns_eq _ _ (capDescription_reduced K q hK) rfl

theorem capDescription_length (K : Nat) (q : List Nat) :
    (capDescription K q).length = runCount q := by
  have hh := runCount_expand _ (maximalRuns_spec q).1
  rw [(maximalRuns_spec q).2] at hh
  simpa [capDescription, capRuns] using hh.symm

theorem capDescription_symbols (K : Nat) (q : List Nat) :
    (capDescription K q).map Prod.fst = (maximalRuns q).map Prod.fst := by
  simp [capDescription, capRuns, List.map_map]

theorem capDescription_bound (K : Nat) (q : List Nat) (r : Run)
    (hr : r ∈ capDescription K q) : r.2 ≤ K := by
  obtain ⟨s, _, hs⟩ := List.mem_map.mp hr
  rw [← hs]
  exact Nat.min_le_right _ _

theorem capDescription_replicate (K a n : Nat) (hn : 0 < n) :
    capDescription K (List.replicate n a) = [(a, min n K)] := by
  have hr : Reduced [(a,n)] := ⟨hn, by simp [expand], trivial⟩
  rw [capDescription_of_reduced K _ [(a,n)] hr (by simp [expand])]
  rfl

theorem capWord_replicate (K a n : Nat) (hn : 0 < n) :
    capWord K (List.replicate n a) = List.replicate (min n K) a := by
  simp [capWord, capDescription_replicate K a n hn, expand]

theorem three_reduced (a b u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (hab : a ≠ b) : Reduced [(a,u), (b,v), (a,u)] := by
  refine ⟨hu, ?_, hv, ?_, hu, ?_, trivial⟩
  · rw [expand_head b v [(a,u)] hv]
    simpa using Ne.symm hab
  · rw [expand_head a u [] hu]
    simpa using hab
  · simp [expand]

theorem capDescription_three (K a b u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (hab : a ≠ b) : capDescription K (three a b u v) =
      [(a,min u K), (b,min v K), (a,min u K)] := by
  rw [capDescription_of_reduced K _ [(a,u),(b,v),(a,u)]
    (three_reduced a b u v hu hv hab) (by simp [expand, three])]
  rfl

theorem capWord_three (K a b u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (hab : a ≠ b) : capWord K (three a b u v) =
      three a b (min u K) (min v K) := by
  unfold capWord
  rw [capDescription_three K a b u v hu hv hab]
  simp [expand, three]

end PaperTemplateCaps
