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

/-! Second ancestry: all physical flat predecessors of the long center-4
    packet have a carry-free full raw word. A genuine G predecessor fails
    already at the first two emitted folded symbols. -/
def OldPair (high : Bool) (s t : Port) : Prop :=
  ∃ z : Port, Edge (if high then 10 else 0) s z ∧ Edge 4 z t

instance (high : Bool) (s t : Port) : Decidable (OldPair high s t) := by
  unfold OldPair
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem old_pair_table : ∀ (high : Bool) (s t : Port), OldPair high s t ↔
    s=t ∧ (high=true ∨ s≠2) := by decide

def OldBody : Nat → Port → Port → List Nat → Prop
  | 0,s,t,xs => s=t ∧ xs=[]
  | u+1,s,t,xs => ∃ (m z : Port) (x y : Fin 19) (rest : List Nat),
      RawEdge (if (decide ((u+1)%2=0) : Bool) then 10 else 0) s m x ∧
      RawEdge 4 m z y ∧ OldBody u z t rest ∧ xs=x.val::y.val::rest

theorem oldBody_id (u : Nat) (s t : Port) (xs : List Nat)
    (h : OldBody u s t xs) : s=t := by
  induction u generalizing s t xs with
  | zero => exact h.1
  | succ u ih =>
    rcases h with ⟨m,z,x,y,rest,hx,hy,hr,_⟩
    have hp : OldPair (decide ((u+1)%2=0)) s z := ⟨m,⟨x,hx⟩,⟨y,hy⟩⟩
    exact ((old_pair_table _ s z).mp hp).1.trans (ih z t rest hr)

theorem oldBody_no_two (u : Nat) (s t : Port) (xs : List Nat)
    (hu : 0<u) (h : OldBody u s t xs) : s≠2 := by
  induction u generalizing s t xs with
  | zero => omega
  | succ u ih =>
    rcases h with ⟨m,z,x,y,rest,hx,hy,hr,_⟩
    have hp : OldPair (decide ((u+1)%2=0)) s z := ⟨m,⟨x,hx⟩,⟨y,hy⟩⟩
    have hpair := (old_pair_table _ s z).mp hp
    by_cases h0 : u=0
    · subst u
      simpa using hpair.2
    · have hz := ih z t rest (by omega) hr
      intro hs
      exact hz (hpair.1.symm.trans hs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem old_raw_pair_at_zero : ∀ (high : Bool) (m z : Port) (x y : Fin 19),
    RawEdge (if high then 10 else 0) 0 m x → RawEdge 4 m z y →
    m=0 ∧ z=0 ∧ x.val≤5 ∧ y.val≤5 := by decide

theorem oldBody_low (u : Nat) (t : Port) (xs : List Nat)
    (h : OldBody u 0 t xs) : ∀ a∈xs, a≤5 := by
  induction u generalizing t xs with
  | zero =>
    have h0 := h.2
    subst xs
    simp
  | succ u ih =>
    rcases h with ⟨m,z,x,y,rest,hx,hy,hr,hxs⟩
    obtain ⟨hm,hz,hx5,hy5⟩ := old_raw_pair_at_zero (decide ((u+1)%2=0)) m z x y hx hy
    subst z
    subst xs
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with ha | ha | ha
    · rwa [ha]
    · rwa [ha]
    · exact ih t rest hr a ha

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ten_end_small : ∀ (s t : Port) (x : Fin 19), RawEdge 10 s t x →
    (t=0 ∨ t=1) →
    (s=0 ∧ t=0 ∧ x=5) ∨ (s=2 ∧ t=1 ∧ x=4) := by decide

theorem center_four (e : Nat) (t : Port) (_he : e≤9)
    (hc : (2*e+lo t)/10=hi t) (hd : (2*e+lo t)%10=4) :
    (e=2 ∧ t=0) ∨ (e=7 ∧ t=1) := by
  have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := (show ∀ s : Port, s=0 ∨ s=1 ∨ s=2 ∨ s=3 by decide) t
  rcases ht with rfl | rfl | rfl | rfl <;>
    simp [lo,hi] at hc hd ⊢ <;> omega

theorem head_low (A B : Nat) (m : Port) (x y : Fin 19)
    (hA : A≤8) (hB : B≤4)
    (hx : RawEdge A 0 m x) (hy : RawEdge B m 0 y) :
    m=0 ∧ x.val≤4 ∧ y.val≤2 ∧ A%2=0 ∧ B%2=0 := by
  have hm := m.isLt
  have hxb := x.isLt
  have hyb := y.isLt
  unfold RawEdge lo hi at hx hy
  simp at hx hy
  have hm0 : m.val=0 := by omega
  have hmz : m=0 := Fin.ext hm0
  subst m
  simp at hx hy
  have hxlt : x.val<10 := by omega
  have hylt : y.val<10 := by omega
  rw [Nat.mod_eq_of_lt hxlt] at hx
  rw [Nat.mod_eq_of_lt hylt] at hy
  have ha' : A=2*x.val := by omega
  have hb' : B=2*y.val := by omega
  refine ⟨rfl,by omega,by omega,?_,?_⟩
  · rw [ha']; omega
  · rw [hb']; omega

def OldRow (A B u : Nat) (t : Port) (xs : List Nat) : Prop :=
  ∃ (m s z : Port) (x y w : Fin 19) (rest : List Nat),
    RawEdge A 0 m x ∧ RawEdge B m s y ∧ OldBody u s z rest ∧
    RawEdge 10 z t w ∧ xs=x.val::y.val::(rest++[w.val])

theorem f_ancestor_low (A B u e : Nat) (t : Port) (xs : List Nat)
    (hA : A≤8) (hB : B≤4) (hu : 0<u) (he : e≤9)
    (hc : (2*e+lo t)/10=hi t) (hd : (2*e+lo t)%10=4)
    (hr : OldRow A B u t xs) :
    e=2 ∧ t=0 ∧ A%2=0 ∧ B%2=0 ∧ ∀ a∈xs, a≤5 := by
  rcases hr with ⟨m,s,z,x,y,w,rest,hx,hy,hbody,hw,hxs⟩
  have hz := oldBody_id u s z rest hbody
  have hnot := oldBody_no_two u s z rest hu hbody
  have hnotz : z≠2 := by rwa [← hz]
  have hc4 := center_four e t he hc hd
  have ht : t=0 ∨ t=1 := by
    rcases hc4 with ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hlast := ten_end_small z t w hw ht
  have hlast0 : z=0 ∧ t=0 ∧ w=5 := by
    rcases hlast with h | h
    · exact h
    · exact False.elim (hnotz h.1)
  obtain ⟨hz0,ht0,hw5⟩ := hlast0
  have hs0 := hz.trans hz0
  have he2 : e=2 := by
    rcases hc4 with h | h
    · exact h.1
    · rw [ht0] at h
      have hn : (0 : Port) ≠ 1 := by decide
      exact False.elim (hn h.2)
  rw [hs0] at hy hbody
  have hhead := head_low A B m x y hA hB hx hy
  have hlow := oldBody_low u z rest hbody
  refine ⟨he2,ht0,hhead.2.2.2.1,hhead.2.2.2.2,?_⟩
  intro a ha
  rw [hxs] at ha
  simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with ha | ha | ha | ha
  · rw [ha]; omega
  · rw [ha]; omega
  · exact hlow a ha
  · rw [ha,hw5]; decide

theorem grow_second_bound (p h d A B : Nat)
    (_hp : p≤18) (hh : h≤1)
    (hg : (p+h)/10=1) (hA : A=1+p%10)
    (hB : B=d+(p+h)%10) (hlo : 6≤A) (hhi : A≤8) :
    5≤B := by omega

#print axioms old_pair_table
#print axioms oldBody_id
#print axioms oldBody_no_two
#print axioms old_raw_pair_at_zero
#print axioms oldBody_low
#print axioms ten_end_small
#print axioms center_four
#print axioms head_low
#print axioms f_ancestor_low
#print axioms grow_second_bound

end AlternativeBirthPredecessor
