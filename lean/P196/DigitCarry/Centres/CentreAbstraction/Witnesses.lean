import P196.DigitCarry.Centres.CentreAbstraction.Numeric
import P196.DigitCarry.Centres.CentreAbstraction.Data

namespace PaperCentreAbstraction

open DecimalDigits FoldedDecimal PaperLowCenters

def row (q : List Nat) (i : Nat) : Nat := q[i]?.getD 0

def Valid (q : List Nat) : Prop :=
  0 < q.length ∧ 0 < row q 0 ∧
  ∀ i : Fin q.length, row q i ≤ 18 ∧ row q i = row q (q.length-1-i) ∧
    (i.val = q.length-1-i → row q i % 2 = 0)

instance (q : List Nat) : Decidable (Valid q) := by unfold Valid; infer_instance

theorem valid_admissible (q : List Nat) (h : Valid q) : Admissible q.length (row q) :=
  ⟨h.1,h.2.1,(fun i hi => (h.2.2 ⟨i,hi⟩).1),
    (fun i hi => (h.2.2 ⟨i,hi⟩).2.1),(fun i hi => (h.2.2 ⟨i,hi⟩).2.2)⟩

def Checked (q : List Nat) (s t : State) : Prop :=
  Valid q ∧ Matches s q.length (row q) ∧
    Matches t (nextWidth (row q) q.length) (nextColumns (row q) q.length)

instance (q : List Nat) (s t : State) : Decidable (Checked q s t) := by
  unfold Checked; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fixture_checked : ∀ s t : State, Edge s t → Checked (fixture s t) s t := by
  decide

theorem every_edge_realized (s t : State) (h : Edge s t) : ConcreteEdge s t := by
  have hc := fixture_checked s t h
  exact concrete_of_word _ _ (valid_admissible _ hc.1) s t hc.2.1 hc.2.2

/-- Exact abstraction: no spurious edges and no missing actual transition. -/
theorem edge_iff_actual (s t : State) : Edge s t ↔ ConcreteEdge s t :=
  ⟨every_edge_realized s t,numeric_transition_sound s t⟩

def states : List State := List.finRange 29
def edges : List (State × State) := states.flatMap fun s =>
  (states.filter fun t => decide (Edge s t)).map fun t => (s,t)

theorem state_count : states.length = 29 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_count : edges.length = 188 := by decide

theorem states_complete (s : State) : s ∈ states := by
  have h : ∀ t : State, t ∈ states := by decide
  exact h s

theorem edges_complete (s t : State) : (s,t) ∈ edges ↔ Edge s t := by
  simp [edges,List.mem_flatMap,List.mem_map,List.mem_filter,states_complete]

def unsafeFixture (s : State) : List Nat :=
  if parity s = 1 then [1,coeff s,1]
  else if coeff s = 11 then [11,11] else [1,coeff s,coeff s,1]

def BadChecked (s : State) (q : List Nat) : Prop :=
  Valid q ∧ Matches s q.length (row q) ∧
    ((∀ i : Fin q.length, row q i ≤ 9) ∨
    (row q 0 = 11 ∧ ∀ i : Fin q.length, row q i = 0 ∨ row q i = 11))

instance (s : State) (q : List Nat) : Decidable (BadChecked s q) := by
  unfold BadChecked; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unsafe_fixtures : ∀ s : State, ¬Safe s → BadChecked s (unsafeFixture s) := by
  decide

theorem unsafe_counterexample (s : State) (h : ¬Safe s) :
    ∃ n d L, 0 < n ∧ Canonical n d L ∧ Matches s L (columnSum d L) ∧
      Lychrel196.Palindrome (Lychrel196.step n) := by
  have hf := unsafe_fixtures s h
  have hb : BadWord (unsafeFixture s).length (row (unsafeFixture s)) := by
    rcases hf.2.2 with hb | ⟨hz,hb⟩
    · exact Or.inl (fun i hi => hb ⟨i,hi⟩)
    · exact Or.inr ⟨hz,fun i hi => hb ⟨i,hi⟩⟩
  obtain ⟨n,d,hn,hd,hm,hp⟩ := bad_word_counterexample s _ _ (valid_admissible _ hf.1) hf.2.1 hb
  exact ⟨n,d,_,hn,hd,hm,hp⟩

theorem universally_safe_iff (s : State) : UniversallySafe s ↔ Safe s := by
  constructor
  · intro h
    by_cases hs : Safe s
    · exact hs
    · obtain ⟨n,d,L,_,hd,hm,hp⟩ := unsafe_counterexample s hs
      exact False.elim (h n d L hd hm hp)
  · exact safe_universal s

end PaperCentreAbstraction
