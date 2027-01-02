import Std

/-! Exact local flat predecessor arithmetic. The physical contact reachability
    implications are documented separately; no all-time assertion. -/
namespace AlternativeBirthPredecessor
abbrev Port := Fin 4
def lo (s : Port) : Nat := s.val / 2
def hi (s : Port) : Nat := s.val % 2

/-- Original flat emission equation in finite carry coordinates. -/
instance decidableExistsFin {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    Decidable (∃ x, P x) :=
  decidable_of_iff (¬ ∀ x, ¬ P x) Classical.not_forall_not

def RawEdge (v : Nat) (s t : Port) (x : Fin 19) : Prop :=
    (x.val + lo s) / 10 = lo t ∧
    (x.val + hi t) / 10 = hi s ∧
    (x.val + lo s) % 10 + (x.val + hi t) % 10 = v

instance (v : Nat) (s t : Port) (x : Fin 19) : Decidable (RawEdge v s t x) := by
  unfold RawEdge
  infer_instance

def Edge (v : Nat) (s t : Port) : Prop := ∃ x : Fin 19, RawEdge v s t x

instance (v : Nat) (s t : Port) : Decidable (Edge v s t) := by
  unfold Edge
  infer_instance

def PairEdge (s t : Port) : Prop := ∃ z : Port, Edge 0 s z ∧ Edge 9 z t

instance (s t : Port) : Decidable (PairEdge s t) := by
  unfold PairEdge
  infer_instance

def Pump : Nat → Port → Port → Prop
  | 0, s, t => s = t
  | u+1, s, t => ∃ z, Pump u s z ∧ PairEdge z t

def Suffix (u : Nat) (s t : Port) : Prop :=
  ∃ z, Pump u s z ∧ Edge 0 z t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_zero : ∀ s t : Port, Edge 0 s t ↔
    (s=0 ∧ t=0) ∨ (s=1 ∧ t=2) ∨ (s=3 ∧ t=3) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_nine : ∀ s t : Port, Edge 9 s t ↔
    (s=0 ∧ t=1) ∨ (s=1 ∧ t=1) ∨ (s=1 ∧ t=3) ∨
    (s=2 ∧ t=0) ∨ (s=2 ∧ t=2) ∨ (s=3 ∧ t=2) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_table : ∀ s t : Port, PairEdge s t ↔
    (s=0 ∧ t=1) ∨ (s=1 ∧ (t=0 ∨ t=2)) ∨ (s=3 ∧ t=2) := by decide

theorem pair_to_zero (s : Port) : PairEdge s 0 ↔ s=1 := by
  rw [pair_table]
  decide +revert

theorem pair_to_one (s : Port) : PairEdge s 1 ↔ s=0 := by
  rw [pair_table]
  decide +revert

theorem pair_not_three (s : Port) : ¬ PairEdge s 3 := by
  rw [pair_table]
  decide +revert

theorem pump_small (u : Nat) :
    (∀ s : Port, Pump u s 0 ↔ s = if u%2=0 then 0 else 1) ∧
    (∀ s : Port, Pump u s 1 ↔ s = if u%2=0 then 1 else 0) := by
  induction u with
  | zero => simp [Pump]
  | succ u ih =>
    constructor
    · intro s
      simp only [Pump, pair_to_zero, exists_eq_right, ih.2]
      have h : u%2=0 ∨ u%2=1 := by omega
      rcases h with h|h
      · have hh : (u+1)%2≠0 := by omega
        simp [h, hh]
      · have hh : (u+1)%2=0 := by omega
        simp [h, hh]
    · intro s
      simp only [Pump, pair_to_one, exists_eq_right, ih.1]
      have h : u%2=0 ∨ u%2=1 := by omega
      rcases h with h|h
      · have hh : (u+1)%2≠0 := by omega
        simp [h, hh]
      · have hh : (u+1)%2=0 := by omega
        simp [h, hh]

theorem zero_to_two (s : Port) : Edge 0 s 2 ↔ s=1 := by
  rw [edge_zero]
  decide +revert

theorem zero_to_three (s : Port) : Edge 0 s 3 ↔ s=3 := by
  rw [edge_zero]
  decide +revert

theorem suffix_two (u : Nat) (s : Port) :
    Suffix u s 2 ↔ s = if u%2=0 then 1 else 0 := by
  simp only [Suffix, zero_to_two, exists_eq_right, (pump_small u).2]

theorem suffix_three_impossible (u : Nat) (s : Port) (hu : 0<u) :
    ¬ Suffix u s 3 := by
  cases u with
  | zero => omega
  | succ u =>
    simp only [Suffix, zero_to_three, exists_eq_right, Pump]
    rintro ⟨z, _, hz⟩
    exact pair_not_three z hz

theorem center_nine (e a b : Nat) (he : e≤9) (ha : a≤1) (_hb : b≤1)
    (h1 : (2*e+a)/10=b) (h2 : (2*e+a)%10=9) :
    (e=4 ∧ a=1 ∧ b=0) ∨ (e=9 ∧ a=1 ∧ b=1) := by omega

theorem grow_head_bound (d : Nat) (hd : d≤9) : 1+d≤10 := by omega

/- The two exterior cells, quantified over all valid digit choices, not over seed sizes. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem head_two :
    ∀ i : Fin 8, ∀ j : Fin 9, ∀ e : Fin 2,
      0<i.val →
      ((∃ m : Port, Edge (10+i.val) 0 m ∧ Edge j.val m ⟨e.val, by omega⟩)
        ↔ i.val%2=0 ∧ j.val%2=e.val) := by decide


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem raw_zero : ∀ (s t : Port) (x : Fin 19), RawEdge 0 s t x ↔
    (s=0 ∧ t=0 ∧ x=0) ∨ (s=1 ∧ t=2 ∧ x=10) ∨
    (s=3 ∧ t=3 ∧ x=9) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem raw_nine : ∀ (s t : Port) (x : Fin 19), RawEdge 9 s t x ↔
    (s=0 ∧ t=1 ∧ x=4) ∨ (s=1 ∧ t=1 ∧ x=9) ∨
    (s=1 ∧ t=3 ∧ x=14) ∨ (s=2 ∧ t=0 ∧ x=4) ∨
    (s=2 ∧ t=2 ∧ x=9) ∨ (s=3 ∧ t=2 ∧ x=14) := by decide

def Packet (i j u : Nat) (t : Port) : Prop :=
  ∃ m s : Port, Edge (10+i) 0 m ∧ Edge j m s ∧ Suffix u s t

theorem packet_terminal_three (i j u : Nat) (hu : 0<u) :
    ¬ Packet i j u 3 := by
  rintro ⟨m,s,_,_,ht⟩
  exact suffix_three_impossible u s hu ht

theorem packet_terminal_two (i : Fin 8) (j : Fin 9) (u : Nat)
    (h : 0<i.val) :
    Packet i.val j.val u 2 ↔
      i.val%2=0 ∧ j.val%2=if u%2=0 then 1 else 0 := by
  have hp : u%2=0 ∨ u%2=1 := by omega
  rcases hp with h0 | h1
  · have hh := head_two i j (1 : Fin 2) h
    simpa [Packet, suffix_two, h0] using hh
  · have hh := head_two i j (0 : Fin 2) h
    simpa [Packet, suffix_two, h1] using hh

theorem head_raw_values (i j : Nat) (m : Port) (e : Fin 2)
    (x y : Fin 19) (hi' : i≤7) (hj' : j≤8) (hin : 0<i)
    (hx : RawEdge (10+i) 0 m x)
    (hy : RawEdge j m ⟨e.val, by omega⟩ y) :
    x.val=(10+i)/2 ∧ y.val=(j-e.val)/2 := by
  unfold RawEdge lo hi at hx hy
  have hm := m.isLt
  have he := e.isLt
  have hxb := x.isLt
  have hyb := y.isLt
  simp at hx hy
  have hx0 : x.val / 10 = 0 := by omega
  have hm0 : m.val / 2 = 0 := by omega
  have he0 : e.val / 2 = 0 := by omega
  have he1 : e.val % 2 = e.val := by omega
  rw [hm0, he0, he1] at hy
  have hy0 : y.val < 10 := by omega
  have hmb : m.val % 2 = 0 := by omega
  have hje : e.val ≤ j := by omega
  omega

#print axioms raw_zero
#print axioms raw_nine
#print axioms packet_terminal_three
#print axioms packet_terminal_two
#print axioms head_raw_values

#print axioms edge_zero
#print axioms edge_nine
#print axioms pair_table
#print axioms pump_small
#print axioms suffix_two
#print axioms suffix_three_impossible
#print axioms center_nine
#print axioms grow_head_bound
#print axioms head_two
end AlternativeBirthPredecessor
