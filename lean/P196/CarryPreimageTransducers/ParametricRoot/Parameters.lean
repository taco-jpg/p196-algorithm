import P196.CarryPreimageTransducers.ParametricRoot.Binary

/-! The three disjoint arithmetic cases. These are derived from the two
literal binary runs; their converse will construct every carry history. -/

namespace P196.PaperParametricRoot

structure Parameters (a b e u v : Nat) : Prop where
  positive : 0<e
  low : u<a
  high : v<2*a
  balance : (a+1)*e+u=2*a+v
  base : b=a*e+u+1

def Cases (a b e u v : Nat) : Prop :=
  (e=1 ∧ u=a-1 ∧ v=0 ∧ b=2*a) ∨
  (e=2 ∧ u<a ∧ v=u+2 ∧ b=2*a+u+1) ∨
  (e=3 ∧ u+4≤a ∧ v=u+a+3 ∧ b=3*a+u+1)

def Allowed (a b : Nat) : Prop :=
  b=2*a ∨ (2*a+1≤b ∧ b≤3*a) ∨ (3*a+1≤b ∧ b+3≤4*a)

instance (a b : Nat) : Decidable (Allowed a b) := inferInstanceAs (Decidable
  (b=2*a ∨ (2*a+1≤b ∧ b≤3*a) ∨ (3*a+1≤b ∧ b+3≤4*a)))

def small (a b : Nat) : Nat := if b=2*a then 1 else if b≤3*a then 2 else 3
def low (a b : Nat) : Nat := if b=2*a then a-1 else if b≤3*a then b-(2*a+1) else b-(3*a+1)
def high (a b : Nat) : Nat := if b=2*a then 0 else if b≤3*a then low a b+2 else low a b+a+3
def entry (a b : Nat) : Nat := 2*a+high a b

theorem parameters_cases (a b e u v : Nat) (ha : 2≤a)
    (h : Parameters a b e u v) : Cases a b e u v := by
  have he : e≤3 := by
    by_cases he : e≤3
    · exact he
    · have hm := Nat.mul_le_mul_left (a+1) (show 4≤e by omega)
      have hv := h.high
      have hb := h.balance
      omega
  have hp := h.positive
  have hu := h.low
  have hv := h.high
  have hbal := h.balance
  have hbase := h.base
  rcases (show e=1 ∨ e=2 ∨ e=3 by omega) with rfl | rfl | rfl
  · left
    simp only [Nat.mul_one] at hbal hbase
    exact ⟨rfl,by omega,by omega,by omega⟩
  · right; left
    simp only [Nat.add_mul,Nat.one_mul] at hbal
    exact ⟨rfl,hu,by omega,by omega⟩
  · right; right
    simp only [Nat.add_mul,Nat.one_mul] at hbal
    exact ⟨rfl,by omega,by omega,by omega⟩

theorem cases_parameters (a b e u v : Nat) (ha : 2≤a)
    (h : Cases a b e u v) : Parameters a b e u v := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,hu,rfl,rfl⟩ | ⟨rfl,hu,rfl,rfl⟩
  all_goals constructor <;> (try simp only [Nat.mul_one,Nat.add_mul,Nat.one_mul]) <;> omega

theorem cases_computed (a b e u v : Nat) (_ha : 2≤a) (h : Cases a b e u v) :
    Allowed a b ∧ e=small a b ∧ u=low a b ∧ v=high a b := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,hu,rfl,rfl⟩ | ⟨rfl,hu,rfl,rfl⟩
  · simp [Allowed,small,low,high]
  · have hn : 2*a+u+1≠2*a := by omega
    have hl : 2*a+u+1≤3*a := by omega
    refine ⟨Or.inr (Or.inl ⟨by omega,hl⟩),?_,?_,?_⟩
    · simp [small,hn,hl]
    · simp [low,hn,hl]; omega
    · simp [high,low,hn,hl]; omega
  · have hn : 3*a+u+1≠2*a := by omega
    have hl : ¬ 3*a+u+1≤3*a := by omega
    refine ⟨Or.inr (Or.inr ⟨by omega,by omega⟩),?_,?_,?_⟩
    · simp [small,hn,hl]
    · simp [low,hn,hl]; omega
    · simp [high,low,hn,hl]; omega

theorem computed_cases (a b : Nat) (_ha : 2≤a) (h : Allowed a b) :
    Cases a b (small a b) (low a b) (high a b) := by
  rcases h with h | ⟨hlo,hhi⟩ | ⟨hlo,hhi⟩
  · rw [h]
    exact Or.inl ⟨by simp [small],by simp [low],by simp [high],rfl⟩
  · have hn : b≠2*a := by omega
    simp only [Cases,small,low,high,hn,if_false,hhi,if_true]
    right; left
    exact ⟨trivial,by omega,trivial,by omega⟩
  · have hn : b≠2*a := by omega
    have hl : ¬ b≤3*a := by omega
    simp only [Cases,small,low,high,hn,if_false,hl]
    right; right
    exact ⟨trivial,by omega,trivial,by omega⟩

theorem computed_parameters (a b : Nat) (ha : 2≤a) (h : Allowed a b) :
    Parameters a b (small a b) (low a b) (high a b) :=
  cases_parameters _ _ _ _ _ ha (computed_cases a b ha h)

theorem parameters_unique (a b e u v : Nat) (ha : 2≤a)
    (h : Parameters a b e u v) :
    Allowed a b ∧ e=small a b ∧ u=low a b ∧ v=high a b :=
  cases_computed _ _ _ _ _ ha (parameters_cases _ _ _ _ _ ha h)

theorem allowed_bounds (a b : Nat) (ha : 2≤a) (h : Allowed a b) :
    4≤b ∧ b≤entry a b ∧ entry a b≤2*b-2 ∧
      small a b+b=entry a b+1 := by
  have hc := computed_cases a b ha h
  generalize he : small a b=e at hc ⊢
  generalize hu : low a b=u at hc
  generalize hv : high a b=v at hc
  unfold entry
  rw [hv]
  rcases hc with ⟨rfl,hU,rfl,rfl⟩ | ⟨rfl,hU,rfl,rfl⟩ | ⟨rfl,hU,rfl,rfl⟩ <;> omega

theorem allowed_two (b : Nat) : Allowed 2 b ↔ 4≤b ∧ b≤6 := by
  simp only [Allowed]
  omega

theorem allowed_interval (a b : Nat) (ha : 4≤a) :
    Allowed a b ↔ 2*a≤b ∧ b+3≤4*a := by
  simp only [Allowed]
  omega

theorem power_two (r : Nat) (hr : 1≤r) : 2≤2^r := by
  cases r with
  | zero => omega
  | succ r =>
    have hp := pow_pos r
    rw [Nat.pow_succ]
    omega

theorem power_four (r : Nat) (hr : 2≤r) : 4≤2^r := by
  cases r with
  | zero => omega
  | succ r =>
    have hp := power_two r (by omega)
    rw [Nat.pow_succ]
    omega

theorem allowed_powers (r b : Nat) (hr : 1≤r) :
    Allowed (2^r) b ↔
      (if r=1 then 4≤b ∧ b≤6 else 2^(r+1)≤b ∧ b+3≤2^(r+2)) := by
  by_cases he : r=1
  · subst r
    simpa using allowed_two b
  · rw [if_neg he,allowed_interval _ _ (power_four r (by omega))]
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
    omega

end P196.PaperParametricRoot
