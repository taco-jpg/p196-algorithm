import P196.Bands.MultiCounterJunction.Transducer

/-!
# Canonical-root obstruction for arbitrary radices

The root ports are the actual canonical ports of the existing exact carry
transducer.  No scalar recurrence or first-column classification is assumed.
-/
namespace P196.PaperRootRun

open MultiCounterJunction

def rootState (g : Bool) : TState :=
  ⟨0, if g then 1 else 0, if g then 1 else 0, false⟩

def RootStep (b : Nat) (g : Bool) (x y : Nat) : Prop :=
  ∃ u, TStep b (if g then 1 else 0) x y (rootState g) u

theorem root_step_iff (b : Nat) (g : Bool) (x y : Nat) :
    RootStep b g x y ↔ ∃ h, h ≤ 1 ∧
      (x + h) / b = (if g then 1 else 0) ∧
      y = x % b + (if g then 1 else (x + h) % b) := by
  unfold RootStep TStep
  constructor
  · rintro ⟨u,c,hc,hd,hy,_⟩
    refine ⟨c,hc,?_,?_⟩
    · cases g <;> simpa [rootState] using hd
    · cases g <;> simpa [rootState] using hy
  · rintro ⟨c,hc,hd,hy⟩
    refine ⟨_,c,hc,?_,?_,rfl⟩
    · cases g <;> simpa [rootState] using hd
    · cases g <;> simpa [rootState] using hy

theorem overflow_description {b x y : Nat} (hb : 2 ≤ b)
    (h : RootStep b true x y) :
    (x = b - 1 ∧ y = b) ∨ (b ≤ x ∧ x < 2 * b ∧ y = x - b + 1) := by
  obtain ⟨c,hc,hd,hy⟩ := (root_step_iff b true x y).1 h
  simp only [↓reduceIte] at hd hy
  have hh := (Nat.div_eq_iff (show 0 < b by omega)).1 hd
  have hlo : b ≤ x + c := by simpa using hh.1
  have hhi : x + c < 2 * b := by omega
  by_cases hx : x < b
  · left
    rw [Nat.mod_eq_of_lt hx] at hy
    omega
  · right
    have hxb : b ≤ x := by omega
    rw [Nat.mod_eq_sub_mod hxb, Nat.mod_eq_of_lt (show x - b < b by omega)] at hy
    exact ⟨hxb, by omega, hy⟩

/-- The two initial overflow columns have exactly the two paper triples. -/
theorem two_overflows {b x y z : Nat} (hb : 2 ≤ b) (hx : x ≤ 2 * b - 2)
    (hxy : RootStep b true x y) (hyz : RootStep b true y z) :
    (x = b - 1 ∧ y = b ∧ z = 1) ∨
      (x = 2 * b - 2 ∧ y = b - 1 ∧ z = b) := by
  have ha := overflow_description hb hxy
  have hb' := overflow_description hb hyz
  rcases ha with ⟨hx1,hy1⟩ | ⟨hx1,hx2,hy1⟩
  · left
    rcases hb' with ⟨hy2,hz⟩ | ⟨hy2,hy3,hz⟩ <;> omega
  · right
    rcases hb' with ⟨hy2,hz⟩ | ⟨hy2,hy3,hz⟩ <;> omega

/-- At a nonoverflow root column the exact recurrence is 2*x+h. -/
theorem nongrowth_description {b x y : Nat} (hb : 2 ≤ b)
    (h : RootStep b false x y) :
    x < b ∧ ∃ c, c ≤ 1 ∧ x + c < b ∧ y = 2 * x + c := by
  obtain ⟨c,hc,hd,hy⟩ := (root_step_iff b false x y).1 h
  change (x + c) / b = 0 at hd
  change y = x % b + (x + c) % b at hy
  have hrange := (Nat.div_eq_iff (show 0 < b by omega)).1 hd
  have hlt : x + c < b := by omega
  have hx : x < b := by omega
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hlt] at hy
  exact ⟨hx,c,hc,hlt,by omega⟩

/-- The first following zero selects the unique reset to coefficient one. -/
theorem two_overflows_then_zero {b x y z w : Nat} (hb : 2 ≤ b)
    (hx : x ≤ 2 * b - 2) (hxy : RootStep b true x y)
    (hyz : RootStep b true y z) (hzw : RootStep b false z w) :
    x = b - 1 ∧ y = b ∧ z = 1 := by
  have hlt := (nongrowth_description hb hzw).1
  rcases two_overflows hb hx hxy hyz with h | h
  · exact h
  · omega

/-- All lengths of a nonoverflow continuation from the forced reset. -/
theorem nongrowth_run_bound (b q : Nat) (hb : 2 ≤ b) (x : Nat → Nat)
    (hx : x 0 = 1)
    (hs : ∀ j, j < q → RootStep b false (x j) (x (j + 1))) :
    x q + 1 ≤ 2 ^ (q + 1) := by
  have h : ∀ j, j ≤ q → x j + 1 ≤ 2 ^ (j + 1) := by
    intro j
    induction j with
    | zero => intro _; simp [hx]
    | succ j ih =>
      intro hj
      have hp := ih (by omega)
      obtain ⟨_,c,hc,_,he⟩ := nongrowth_description hb (hs j (by omega))
      rw [Nat.pow_succ]
      omega
  exact h q (by omega)

/-- An actual root prefix 11 0^r 1 forces b <= 2^(r+1), for every r>=1. -/
theorem root_prefix_bound (b r : Nat) (hb : 2 ≤ b) (hr : 1 ≤ r)
    (x : Nat → Nat) (hx : x 0 ≤ 2 * b - 2)
    (h0 : RootStep b true (x 0) (x 1))
    (h1 : RootStep b true (x 1) (x 2))
    (hz : ∀ j, j < r → RootStep b false (x (j + 2)) (x (j + 3)))
    (hlast : RootStep b true (x (r + 2)) (x (r + 3))) :
    b ≤ 2 ^ (r + 1) := by
  have ht := two_overflows_then_zero hb hx h0 h1 (hz 0 (by omega))
  have hreset : x 2 = 1 := ht.2.2
  have hbound := nongrowth_run_bound b r hb (fun j => x (j + 2)) hreset
    (by intro j hj; simpa [Nat.add_assoc] using hz j hj)
  obtain ⟨c,hc,hd,_⟩ := (root_step_iff b true _ _).1 hlast
  simp only [↓reduceIte] at hd
  have hge := ((Nat.div_eq_iff (show 0 < b by omega)).1 hd).1
  simp only [Nat.mul_one] at hge
  dsimp only at hbound
  omega

theorem root_prefix_impossible (b r : Nat) (hb : 2 ≤ b) (hr : 1 ≤ r)
    (hlarge : 2 ^ (r + 1) < b) (x : Nat → Nat) (hx : x 0 ≤ 2 * b - 2)
    (h0 : RootStep b true (x 0) (x 1))
    (h1 : RootStep b true (x 1) (x 2))
    (hz : ∀ j, j < r → RootStep b false (x (j + 2)) (x (j + 3)))
    (hlast : RootStep b true (x (r + 2)) (x (r + 3))) : False := by
  have h := root_prefix_bound b r hb hr x hx h0 h1 hz hlast
  omega

end P196.PaperRootRun
