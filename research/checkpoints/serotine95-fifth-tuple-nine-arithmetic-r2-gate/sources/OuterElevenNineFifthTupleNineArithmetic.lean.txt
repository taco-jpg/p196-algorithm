import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
Symbolic necessary fifth-coordinate cover for the SAME row-six fourth = 9
branch. No saved finite-table membership occurs in any premise.
The arithmetic is separated into short quotient windows and local joins.
Native verification is pending.
-/

private theorem window (n : Nat) (_lo : 10 ≤ n) (_hi : n < 20) :
    n % 10 + 10 = n := by
  have _q : n / 10 = 1 := by omega
  have _m := Nat.mod_add_div n 10
  omega

private theorem initial_low (a v c : Nat) (_c : c ≤ 1)
    (_cut : (a + c) / 10 = 0)
    (_eq : v = a % 10 + (a + c) % 10) :
    v = 2 * a + c := by
  have _am : a % 10 = a := Nat.mod_eq_of_lt (by omega)
  have _acm : (a + c) % 10 = a + c := Nat.mod_eq_of_lt (by omega)
  omega

private theorem initial_high (a v c : Nat) (_a : a ≤ 18) (_c : c ≤ 1)
    (_cut : (a + c) / 10 = 1)
    (_eq : v = a % 10 + (a + c) % 10) :
    (a = 9 ∧ c = 1 ∧ v = 9) ∨
      (10 ≤ a ∧ v + 20 = 2 * a + c) := by
  have _acm := window (a + c) (by omega) (by omega)
  by_cases _small : a < 10
  · have _am : a % 10 = a := Nat.mod_eq_of_lt _small
    left
    omega
  · have _am := window a (by omega) (by omega)
    right
    omega

private theorem bad_last_nongrowth (w z c : Nat) (_c : c ≤ 1)
    (_w : (6 ≤ w ∧ w ≤ 7) ∨ (16 ≤ w ∧ w ≤ 17))
    (_eq : z = w % 10 + (w + c) % 10) (_z : z ≤ 9) : False := by
  rcases _w with _small | _large
  · have _m0 : w % 10 = w := Nat.mod_eq_of_lt (by omega)
    have _m1 : (w + c) % 10 = w + c := Nat.mod_eq_of_lt (by omega)
    omega
  · have _m0 := window w (by omega) (by omega)
    have _m1 := window (w + c) (by omega) (by omega)
    omega

private theorem bad_two_nongrowth (v w z c d : Nat)
    (_c : c ≤ 1) (_d : d ≤ 1)
    (_v : v = 3 ∨ v = 8 ∨ v = 13 ∨ v = 18)
    (_eq1 : w = v % 10 + (v + c) % 10)
    (_eq2 : z = w % 10 + (w + d) % 10) (_z : z ≤ 9) : False := by
  have _w : (6 ≤ w ∧ w ≤ 7) ∨ (16 ≤ w ∧ w ≤ 17) := by
    rcases _v with rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
  exact bad_last_nongrowth w z d _d _w _eq2 _z

private theorem small_growth (u v c : Nat) (_u : u ≤ 3) (_c : c ≤ 1)
    (_eq : v = (u + 1) % 10 + (9 + (u + c) / 10) % 10) :
    (u + c) / 10 = 0 ∧ v = u + 10 := by
  have _q : (u + c) / 10 = 0 := by omega
  have _m : (u + 1) % 10 = u + 1 := Nat.mod_eq_of_lt (by omega)
  omega

private theorem small_growth_cut_impossible (u v w c d : Nat)
    (_u : u ≤ 3) (_c : c ≤ 1) (_d : d ≤ 1)
    (_v : v = u + 10)
    (_eq : w = v % 10 + (v + c) % 10)
    (_cut : (w + d) / 10 = 1) : False := by
  have _m0 := window v (by omega) (by omega)
  have _m1 := window (v + c) (by omega) (by omega)
  omega

private theorem excluded_growth (u v c : Nat) (_c : c ≤ 1)
    (_u : u = 8 ∨ u = 12 ∨ u = 17)
    (_eq : v = (u + 1) % 10 + (9 + (u + c) / 10) % 10) :
    v = 3 ∨ v = 8 ∨ v = 13 ∨ v = 18 := by
  rcases _u with rfl | rfl | rfl
  · have _q : (8 + c) / 10 = 0 := by omega
    omega
  · have _q : (12 + c) / 10 = 1 := by omega
    omega
  · have _q : (17 + c) / 10 = 1 := by omega
    omega

private theorem lower_from_no_small (u : Nat) (_h : u ≤ 3 → False) :
    4 ≤ u := by
  apply Decidable.byContradiction
  intro h
  exact _h (by omega)

private theorem future_join (u : Nat) (_lo : 4 ≤ u) (_hi : u ≤ 18)
    (_bad : u = 8 ∨ u = 12 ∨ u = 17 → False) :
    u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
      u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18 := by
  have h8 : u ≠ 8 := by
    intro h
    exact _bad (Or.inl h)
  have h12 : u ≠ 12 := by
    intro h
    exact _bad (Or.inr (Or.inl h))
  have h17 : u ≠ 17 := by
    intro h
    exact _bad (Or.inr (Or.inr h))
  omega

/-- The three actual future fifth equations, with the actual fourth cut,
give the twelve possible row-six fifth values used by the incoming cover. -/
theorem future_fifth_support (u v w z c6 c7 c8 : Nat)
    (_u : u ≤ 18) (_c6 : c6 ≤ 1) (_c7 : c7 ≤ 1) (_c8 : c8 ≤ 1)
    (_e6 : v = (u + 1) % 10 + (9 + (u + c6) / 10) % 10)
    (_e7 : w = v % 10 + (v + c7) % 10)
    (_e8 : z = w % 10 + (w + c8) % 10)
    (_terminal : z ≤ 9)
    (_fourthcut : (u + c6) / 10 = 0 → (w + c8) / 10 = 1) :
    u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
      u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18 := by
  have _lo : 4 ≤ u := lower_from_no_small u (by
    intro _small
    obtain ⟨_q, _v⟩ := small_growth u v c6 _small _c6 _e6
    exact small_growth_cut_impossible u v w c7 c8 _small _c7 _c8
      _v _e7 (_fourthcut _q))
  have _bad : u = 8 ∨ u = 12 ∨ u = 17 → False := by
    intro _cases
    exact bad_two_nongrowth v w z c7 c8 _c7 _c8
      (excluded_growth u v c6 _c6 _cases _e6) _e7 _e8 _terminal
  exact future_join u _lo _u _bad

private theorem low_tail (v w u c d : Nat)
    (_v : 6 ≤ v) (_c : c ≤ 1) (_d : d ≤ 1)
    (_cutv : (v + c) / 10 = 0)
    (_eqw : w = (v + 1) % 10 + (v + c) % 10)
    (_cutw : (w + d) / 10 = 1)
    (_equ : u = w % 10 + (w + d) % 10)
    (_end : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
      u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18) :
    (v = 6 ∧ (u = 6 ∨ u = 7 ∨ u = 9)) ∨
      (v = 7 ∧ (u = 10 ∨ u = 11 ∨ u = 13)) ∨
      (v = 8 ∧ (u = 14 ∨ u = 15 ∨ u = 16)) ∨ (v = 9 ∧ u = 9) := by
  have _vrange : v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by omega
  have _vm : (v + c) % 10 = v + c := Nat.mod_eq_of_lt (by omega)
  rcases _vrange with rfl | rfl | rfl | rfl
  · have _w : w = 13 + c := by omega
    have _m0 := window w (by omega) (by omega)
    have _m1 := window (w + d) (by omega) (by omega)
    omega
  · have _w : w = 15 + c := by omega
    have _m0 := window w (by omega) (by omega)
    have _m1 := window (w + d) (by omega) (by omega)
    omega
  · have _w : w = 17 + c := by omega
    have _m0 := window w (by omega) (by omega)
    have _m1 := window (w + d) (by omega) (by omega)
    omega
  · have _w : w = 9 := by omega
    omega

private theorem high_tail (v w u c d : Nat)
    (_v : v ≤ 18) (_c : c ≤ 1) (_d : d ≤ 1)
    (_cutv : (v + c) / 10 = 1)
    (_eqw : w = (v + 1) % 10 + (v + c) % 10)
    (_cutw : (w + d) / 10 = 1)
    (_equ : u = (w + 1) % 10 + (w + d) % 10)
    (_end : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
      u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18) :
    (v = 15 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) ∨
      (v = 16 ∧ (u = 7 ∨ u = 9 ∨ u = 10)) ∨
      (v = 17 ∧ (u = 11 ∨ u = 13 ∨ u = 14)) ∨
      (v = 18 ∧ (u = 15 ∨ u = 16 ∨ u = 18)) := by
  have _m0 := window (v + 1) (by omega) (by omega)
  have _m1 := window (v + c) (by omega) (by omega)
  have _weq : w + 19 = 2 * v + c := by omega
  have _wbound : w ≤ 18 := by omega
  have _m2 := window (w + 1) (by omega) (by omega)
  have _m3 := window (w + d) (by omega) (by omega)
  have _ueq : u + 19 = 2 * w + d := by omega
  have _vrange : v = 15 ∨ v = 16 ∨ v = 17 ∨ v = 18 := by omega
  rcases _vrange with rfl | rfl | rfl | rfl <;> omega

private theorem growth_seven_low (x v c : Nat)
    (_x : x ≤ 18) (_c : c ≤ 1) (_v : v ≤ 9)
    (_eq : v = x % 10 + 7 + (x + c) / 10) :
    (x = 0 ∧ v = 7) ∨ (x = 1 ∧ v = 8) ∨ (x = 2 ∧ v = 9) ∨
      (x = 10 ∧ v = 8) ∨ (x = 11 ∧ v = 9) := by
  by_cases _lo : x < 9
  · have _q : (x + c) / 10 = 0 := by omega
    have _m : x % 10 = x := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases _eq9 : x = 9
    · subst x
      omega
    · have _q : (x + c) / 10 = 1 := by omega
      have _m := window x (by omega) (by omega)
      omega

private theorem growth_six_low (x v c : Nat)
    (_x : x ≤ 18) (_c : c ≤ 1) (_v : v ≤ 9)
    (_eq : v = (x + 1) % 10 + 6 + (x + c) / 10) :
    (x = 0 ∧ v = 7) ∨ (x = 1 ∧ v = 8) ∨ (x = 2 ∧ v = 9) ∨
      (x = 9 ∧ (v = 6 ∨ v = 7)) ∨
      (x = 10 ∧ v = 8) ∨ (x = 11 ∧ v = 9) := by
  by_cases _lo : x < 9
  · have _q : (x + c) / 10 = 0 := by omega
    have _m : (x + 1) % 10 = x + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases _eq9 : x = 9
    · subst x
      omega
    · have _q : (x + c) / 10 = 1 := by omega
      have _m := window (x + 1) (by omega) (by omega)
      omega

private theorem growth_eight_high (x v c : Nat)
    (_x : x ≤ 18) (_c : c ≤ 1) (_v : 15 ≤ v)
    (_eq : v = (x + 1) % 10 + 8 + (x + c) / 10) :
    (x = 6 ∧ v = 15) ∨ (x = 7 ∧ v = 16) ∨ (x = 8 ∧ v = 17) ∨
      (x = 15 ∧ v = 15) ∨ (x = 16 ∧ v = 16) ∨
      (x = 17 ∧ v = 17) ∨ (x = 18 ∧ v = 18) := by
  by_cases _lo : x < 9
  · have _q : (x + c) / 10 = 0 := by omega
    have _m : (x + 1) % 10 = x + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases _eq9 : x = 9
    · subst x
      omega
    · have _q : (x + c) / 10 = 1 := by omega
      have _m := window (x + 1) (by omega) (by omega)
      omega

private theorem incoming_a (t x v c d : Nat)
    (_t : 3 ≤ t) (_x : x ≤ 18) (_c : c ≤ 1) (_d : d ≤ 1)
    (_cut : (t + c) / 10 = 0)
    (_eqx : x = (t + 1) % 10 + (t + c) % 10)
    (_eqv : v = x % 10 + 7 + (x + d) / 10) (_v : v ≤ 9) :
    (t = 4 ∧ v = 8) ∨ (t = 5 ∧ v = 9) := by
  have _g := growth_seven_low x v d _x _d _v _eqv
  have _m0 : (t + c) % 10 = t + c := Nat.mod_eq_of_lt (by omega)
  by_cases _eq9 : t = 9
  · subst t
    omega
  · have _m1 : (t + 1) % 10 = t + 1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem incoming_b (t x v c d : Nat)
    (_t : t ≤ 18) (_x : x ≤ 18) (_c : c ≤ 1) (_d : d ≤ 1)
    (_cut : (t + c) / 10 = 1)
    (_eqx : x = (t + 1) % 10 + (t + c) % 10)
    (_eqv : v = (x + 1) % 10 + 6 + (x + d) / 10) (_v : v ≤ 9) :
    (t = 9 ∧ v = 7) ∨ (t = 10 ∧ (v = 8 ∨ v = 9)) ∨
      (t = 14 ∧ (v = 6 ∨ v = 7 ∨ v = 8)) ∨ (t = 15 ∧ v = 9) := by
  have _g := growth_six_low x v d _x _d _v _eqv
  have _m0 := window (t + 1) (by omega) (by omega)
  have _m1 := window (t + c) (by omega) (by omega)
  have _eq : x + 19 = 2 * t + c := by omega
  omega

private theorem incoming_c (t x v c d : Nat)
    (_t : t ≤ 18) (_x : x ≤ 18) (_c : c ≤ 1) (_d : d ≤ 1)
    (_cut : (t + c) / 10 = 1)
    (_eqx : x = (t + 1) % 10 + (t + c) % 10)
    (_eqv : v = (x + 1) % 10 + 8 + (x + d) / 10) (_v : 15 ≤ v) :
    (t = 12 ∧ v = 15) ∨ (t = 13 ∧ (v = 16 ∨ v = 17)) ∨
      (t = 17 ∧ (v = 15 ∨ v = 16)) ∨ (t = 18 ∧ (v = 17 ∨ v = 18)) := by
  have _g := growth_eight_high x v d _x _d _v _eqv
  have _m0 := window (t + 1) (by omega) (by omega)
  have _m1 := window (t + c) (by omega) (by omega)
  have _eq : x + 19 = 2 * t + c := by omega
  omega

private theorem early_two (a v t c d : Nat)
    (_a : a ≤ 18) (_v : v ≤ 18) (_c : c ≤ 1) (_d : d ≤ 1)
    (_cut : (a + c) / 10 = 0)
    (_eqv : v = a % 10 + (a + c) % 10)
    (_eqt : t = v % 10 + 4 + (v + d) / 10)
    (_t : t = 4 ∨ t = 5) :
    (t = 4 ∧ a = 0) ∨ (t = 5 ∧ (a = 0 ∨ a = 5)) := by
  have _first := initial_low a v c _c _cut _eqv
  by_cases _lo : v < 9
  · have _q : (v + d) / 10 = 0 := by omega
    have _m : v % 10 = v := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases _eq9 : v = 9
    · subst v
      omega
    · have _q : (v + d) / 10 = 1 := by omega
      have _m := window v (by omega) (by omega)
      omega

private theorem early_six (a v t c d : Nat)
    (_a : a ≤ 18) (_v : v ≤ 18) (_c : c ≤ 1) (_d : d ≤ 1)
    (_cut : (a + c) / 10 = 1)
    (_eqv : v = a % 10 + (a + c) % 10)
    (_eqt : t = (v + 1) % 10 + 3 + (v + d) / 10)
    (_t : t = 4 ∨ t = 5) :
    (t = 4 ∧ (a = 9 ∨ a = 10 ∨ a = 14)) ∨
      (t = 5 ∧ (a = 10 ∨ a = 15)) := by
  have _first := initial_high a v c _a _c _cut _eqv
  by_cases _lo : v < 9
  · have _q : (v + d) / 10 = 0 := by omega
    have _m : (v + 1) % 10 = v + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases _eq9 : v = 9
    · subst v
      omega
    · have _q : (v + d) / 10 = 1 := by omega
      have _m := window (v + 1) (by omega) (by omega)
      omega

private theorem early_four (a v t c d : Nat)
    (_a : a ≤ 18) (_v : v ≤ 18) (_c : c ≤ 1) (_d : d ≤ 1)
    (_cut : (a + c) / 10 = 0)
    (_eqv : v = a % 10 + (a + c) % 10)
    (_eqt : t = v % 10 + 8 + (v + d) / 10)
    (_t : t = 9 ∨ t = 10 ∨ t = 14 ∨ t = 15) :
    (t = 9 ∧ (a = 0 ∨ a = 5)) ∨ (t = 10 ∧ (a = 1 ∨ a = 5)) ∨
      (t = 14 ∧ (a = 3 ∨ a = 7)) ∨ (t = 15 ∧ (a = 3 ∨ a = 8)) := by
  have _first := initial_low a v c _c _cut _eqv
  by_cases _lo : v < 9
  · have _q : (v + d) / 10 = 0 := by omega
    have _m : v % 10 = v := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases _eq9 : v = 9
    · subst v
      omega
    · have _q : (v + d) / 10 = 1 := by omega
      have _m := window v (by omega) (by omega)
      omega

private theorem early_eight (a v t c d : Nat)
    (_a : a ≤ 18) (_v : v ≤ 18) (_c : c ≤ 1) (_d : d ≤ 1)
    (_cut : (a + c) / 10 = 1)
    (_eqv : v = a % 10 + (a + c) % 10)
    (_eqt : t = (v + 1) % 10 + 7 + (v + d) / 10)
    (_t : t = 9 ∨ t = 10 ∨ t = 14 ∨ t = 15) :
    (t = 9 ∧ (a = 10 ∨ a = 15)) ∨ (t = 10 ∧ (a = 11 ∨ a = 15)) ∨
      (t = 14 ∧ (a = 13 ∨ a = 17)) ∨ (t = 15 ∧ (a = 13 ∨ a = 18)) := by
  have _first := initial_high a v c _a _c _cut _eqv
  by_cases _lo : v < 9
  · have _q : (v + d) / 10 = 0 := by omega
    have _m : (v + 1) % 10 = v + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases _eq9 : v = 9
    · subst v
      omega
    · have _q : (v + d) / 10 = 1 := by omega
      have _m := window (v + 1) (by omega) (by omega)
      omega

private theorem early_nine (a v t c d : Nat)
    (_a : a ≤ 18) (_v : v ≤ 18) (_c : c ≤ 1) (_d : d ≤ 1)
    (_cut : (a + c) / 10 = 0)
    (_eqv : v = a % 10 + (a + c) % 10)
    (_eqt : t = (v + 1) % 10 + 8 + (v + d) / 10)
    (_t : t = 12 ∨ t = 13 ∨ t = 17 ∨ t = 18) :
    (t = 12 ∧ (a = 1 ∨ a = 6)) ∨ (t = 13 ∧ (a = 2 ∨ a = 6)) ∨
      (t = 17 ∧ (a = 4 ∨ a = 8)) ∨ (t = 18 ∧ a = 9) := by
  have _first := initial_low a v c _c _cut _eqv
  by_cases _lo : v < 9
  · have _q : (v + d) / 10 = 0 := by omega
    have _m : (v + 1) % 10 = v + 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases _eq9 : v = 9
    · subst v
      omega
    · have _q : (v + d) / 10 = 1 := by omega
      have _m := window (v + 1) (by omega) (by omega)
      omega

private theorem zero_cut_upper (v c : Nat) (_cut : (v + c) / 10 = 0) :
    v ≤ 9 := by omega

private theorem low_growth_lower (x v c : Nat)
    (_eq : v = x % 10 + 7 + (x + c) / 10) : 6 ≤ v := by omega

private theorem six_growth_lower (x v c : Nat)
    (_eq : v = (x + 1) % 10 + 6 + (x + c) / 10) : 6 ≤ v := by omega

private theorem two_start_lower (v t c : Nat)
    (_eq : t = v % 10 + 4 + (v + c) / 10) : 3 ≤ t := by omega

private theorem six_start_lower (v t c : Nat)
    (_eq : t = (v + 1) % 10 + 3 + (v + c) / 10) : 3 ≤ t := by omega

private theorem incoming_a_projection (t v : Nat)
    (_h : (t = 4 ∧ v = 8) ∨ (t = 5 ∧ v = 9)) : t = 4 ∨ t = 5 := by omega

private theorem incoming_b_projection (t v : Nat)
    (_h : (t = 9 ∧ v = 7) ∨ (t = 10 ∧ (v = 8 ∨ v = 9)) ∨
      (t = 14 ∧ (v = 6 ∨ v = 7 ∨ v = 8)) ∨ (t = 15 ∧ v = 9)) : t = 9 ∨ t = 10 ∨ t = 14 ∨ t = 15 := by omega

private theorem incoming_c_projection (t v : Nat)
    (_h : (t = 12 ∧ v = 15) ∨ (t = 13 ∧ (v = 16 ∨ v = 17)) ∨
      (t = 17 ∧ (v = 15 ∨ v = 16)) ∨ (t = 18 ∧ (v = 17 ∨ v = 18))) : t = 12 ∨ t = 13 ∨ t = 17 ∨ t = 18 := by omega

private theorem high_tail_lower (v u : Nat)
    (_h : (v = 15 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) ∨
      (v = 16 ∧ (u = 7 ∨ u = 9 ∨ u = 10)) ∨
      (v = 17 ∧ (u = 11 ∨ u = 13 ∨ u = 14)) ∨
      (v = 18 ∧ (u = 15 ∨ u = 16 ∨ u = 18))) : 15 ≤ v := by omega

private theorem join_two (a t v u : Nat)
    (_early : (t = 4 ∧ a = 0) ∨ (t = 5 ∧ (a = 0 ∨ a = 5)))
    (_incoming : (t = 4 ∧ v = 8) ∨ (t = 5 ∧ v = 9))
    (_tail : (v = 6 ∧ (u = 6 ∨ u = 7 ∨ u = 9)) ∨
      (v = 7 ∧ (u = 10 ∨ u = 11 ∨ u = 13)) ∨
      (v = 8 ∧ (u = 14 ∨ u = 15 ∨ u = 16)) ∨ (v = 9 ∧ u = 9)) :
    (a = 0 ∧ (u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨ (a = 5 ∧ u = 9) := by omega

private theorem join_six (a t v u : Nat)
    (_early : (t = 4 ∧ (a = 9 ∨ a = 10 ∨ a = 14)) ∨
      (t = 5 ∧ (a = 10 ∨ a = 15)))
    (_incoming : (t = 4 ∧ v = 8) ∨ (t = 5 ∧ v = 9))
    (_tail : (v = 6 ∧ (u = 6 ∨ u = 7 ∨ u = 9)) ∨
      (v = 7 ∧ (u = 10 ∨ u = 11 ∨ u = 13)) ∨
      (v = 8 ∧ (u = 14 ∨ u = 15 ∨ u = 16)) ∨ (v = 9 ∧ u = 9)) :
    (a = 9 ∧ (u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 10 ∧ (u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 14 ∧ (u = 14 ∨ u = 15 ∨ u = 16)) ∨ (a = 15 ∧ u = 9) := by omega

private theorem join_four (a t v u : Nat)
    (_early : (t = 9 ∧ (a = 0 ∨ a = 5)) ∨ (t = 10 ∧ (a = 1 ∨ a = 5)) ∨
      (t = 14 ∧ (a = 3 ∨ a = 7)) ∨ (t = 15 ∧ (a = 3 ∨ a = 8)))
    (_incoming : (t = 9 ∧ v = 7) ∨ (t = 10 ∧ (v = 8 ∨ v = 9)) ∨
      (t = 14 ∧ (v = 6 ∨ v = 7 ∨ v = 8)) ∨ (t = 15 ∧ v = 9))
    (_tail : (v = 6 ∧ (u = 6 ∨ u = 7 ∨ u = 9)) ∨
      (v = 7 ∧ (u = 10 ∨ u = 11 ∨ u = 13)) ∨
      (v = 8 ∧ (u = 14 ∨ u = 15 ∨ u = 16)) ∨ (v = 9 ∧ u = 9)) :
    (a = 0 ∧ (u = 10 ∨ u = 11 ∨ u = 13)) ∨
      (a = 1 ∧ (u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 3 ∧ (u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨
        u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 5 ∧ (u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 13 ∨
        u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 7 ∧ (u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨
        u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨ (a = 8 ∧ u = 9) := by omega

private theorem join_eight (a t v u : Nat)
    (_early : (t = 9 ∧ (a = 10 ∨ a = 15)) ∨ (t = 10 ∧ (a = 11 ∨ a = 15)) ∨
      (t = 14 ∧ (a = 13 ∨ a = 17)) ∨ (t = 15 ∧ (a = 13 ∨ a = 18)))
    (_incoming : (t = 9 ∧ v = 7) ∨ (t = 10 ∧ (v = 8 ∨ v = 9)) ∨
      (t = 14 ∧ (v = 6 ∨ v = 7 ∨ v = 8)) ∨ (t = 15 ∧ v = 9))
    (_tail : (v = 6 ∧ (u = 6 ∨ u = 7 ∨ u = 9)) ∨
      (v = 7 ∧ (u = 10 ∨ u = 11 ∨ u = 13)) ∨
      (v = 8 ∧ (u = 14 ∨ u = 15 ∨ u = 16)) ∨ (v = 9 ∧ u = 9)) :
    (a = 10 ∧ (u = 10 ∨ u = 11 ∨ u = 13)) ∨
      (a = 11 ∧ (u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 13 ∧ (u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨
        u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 15 ∧ (u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 13 ∨
        u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 17 ∧ (u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨
        u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨ (a = 18 ∧ u = 9) := by omega

private theorem join_nine (a t v u : Nat)
    (_early : (t = 12 ∧ (a = 1 ∨ a = 6)) ∨ (t = 13 ∧ (a = 2 ∨ a = 6)) ∨
      (t = 17 ∧ (a = 4 ∨ a = 8)) ∨ (t = 18 ∧ a = 9))
    (_incoming : (t = 12 ∧ v = 15) ∨ (t = 13 ∧ (v = 16 ∨ v = 17)) ∨
      (t = 17 ∧ (v = 15 ∨ v = 16)) ∨ (t = 18 ∧ (v = 17 ∨ v = 18)))
    (_tail : (v = 15 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) ∨
      (v = 16 ∧ (u = 7 ∨ u = 9 ∨ u = 10)) ∨
      (v = 17 ∧ (u = 11 ∨ u = 13 ∨ u = 14)) ∨
      (v = 18 ∧ (u = 15 ∨ u = 16 ∨ u = 18))) :
    (a = 1 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) ∨
      (a = 2 ∧ (u = 7 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 13 ∨ u = 14)) ∨
      (a = 4 ∧ (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10)) ∨
      (a = 6 ∧ (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
        u = 11 ∨ u = 13 ∨ u = 14)) ∨
      (a = 8 ∧ (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10)) ∨
      (a = 9 ∧ (u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18)) := by omega

/-- Necessary correlated fifth tuple in the original initial-fourth 2 lane. -/
theorem initial_two_fifth_tuple_cover
    (a v t x w z u c0 c1 c2 c3 c4 c5 : Nat)
    (_a : a ≤ 18) (_v : v ≤ 18) (_t : t ≤ 18)
    (_x : x ≤ 18) (_w : w ≤ 18)
    (_c0 : c0 ≤ 1) (_c1 : c1 ≤ 1) (_c2 : c2 ≤ 1)
    (_c3 : c3 ≤ 1) (_c4 : c4 ≤ 1) (_c5 : c5 ≤ 1)
    (_cut0 : (a + c0) / 10 = 0)
    (_e0 : v = a % 10 + (a + c0) % 10)
    (_e1 : t = v % 10 + 4 + (v + c1) / 10)
    (_cut2 : (t + c2) / 10 = 0)
    (_e2 : x = (t + 1) % 10 + (t + c2) % 10)
    (_e3 : w = x % 10 + 7 + (x + c3) / 10)
    (_cut4 : (w + c4) / 10 = 0)
    (_e4 : z = (w + 1) % 10 + (w + c4) % 10)
    (_cut5 : (z + c5) / 10 = 1)
    (_e5 : u = z % 10 + (z + c5) % 10)
    (_end : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
      u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18) :
    (a = 0 ∧ (u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨ (a = 5 ∧ u = 9) := by
  have _tail := low_tail w z u c4 c5
    (low_growth_lower x w c3 _e3)
    _c4 _c5 _cut4 _e4 _cut5 _e5 _end
  have _incoming := incoming_a t x w c2 c3
    (two_start_lower v t c1 _e1)
    _x _c2 _c3 _cut2 _e2 _e3 (zero_cut_upper w c4 _cut4)
  have _early := early_two a v t c0 c1 _a _v _c0 _c1
    _cut0 _e0 _e1 (incoming_a_projection t w _incoming)
  exact join_two a t w u _early _incoming _tail

/-- Necessary correlated fifth tuple in the original initial-fourth 6 lane. -/
theorem initial_six_fifth_tuple_cover
    (a v t x w z u c0 c1 c2 c3 c4 c5 : Nat)
    (_a : a ≤ 18) (_v : v ≤ 18) (_t : t ≤ 18)
    (_x : x ≤ 18) (_w : w ≤ 18)
    (_c0 : c0 ≤ 1) (_c1 : c1 ≤ 1) (_c2 : c2 ≤ 1)
    (_c3 : c3 ≤ 1) (_c4 : c4 ≤ 1) (_c5 : c5 ≤ 1)
    (_cut0 : (a + c0) / 10 = 1)
    (_e0 : v = a % 10 + (a + c0) % 10)
    (_e1 : t = (v + 1) % 10 + 3 + (v + c1) / 10)
    (_cut2 : (t + c2) / 10 = 0)
    (_e2 : x = (t + 1) % 10 + (t + c2) % 10)
    (_e3 : w = x % 10 + 7 + (x + c3) / 10)
    (_cut4 : (w + c4) / 10 = 0)
    (_e4 : z = (w + 1) % 10 + (w + c4) % 10)
    (_cut5 : (z + c5) / 10 = 1)
    (_e5 : u = z % 10 + (z + c5) % 10)
    (_end : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
      u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18) :
    (a = 9 ∧ (u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 10 ∧ (u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 14 ∧ (u = 14 ∨ u = 15 ∨ u = 16)) ∨ (a = 15 ∧ u = 9) := by
  have _tail := low_tail w z u c4 c5
    (low_growth_lower x w c3 _e3)
    _c4 _c5 _cut4 _e4 _cut5 _e5 _end
  have _incoming := incoming_a t x w c2 c3
    (six_start_lower v t c1 _e1)
    _x _c2 _c3 _cut2 _e2 _e3 (zero_cut_upper w c4 _cut4)
  have _early := early_six a v t c0 c1 _a _v _c0 _c1
    _cut0 _e0 _e1 (incoming_a_projection t w _incoming)
  exact join_six a t w u _early _incoming _tail

/-- Necessary correlated fifth tuple in the original initial-fourth 4 lane. -/
theorem initial_four_fifth_tuple_cover
    (a v t x w z u c0 c1 c2 c3 c4 c5 : Nat)
    (_a : a ≤ 18) (_v : v ≤ 18) (_t : t ≤ 18)
    (_x : x ≤ 18) (_w : w ≤ 18)
    (_c0 : c0 ≤ 1) (_c1 : c1 ≤ 1) (_c2 : c2 ≤ 1)
    (_c3 : c3 ≤ 1) (_c4 : c4 ≤ 1) (_c5 : c5 ≤ 1)
    (_cut0 : (a + c0) / 10 = 0)
    (_e0 : v = a % 10 + (a + c0) % 10)
    (_e1 : t = v % 10 + 8 + (v + c1) / 10)
    (_cut2 : (t + c2) / 10 = 1)
    (_e2 : x = (t + 1) % 10 + (t + c2) % 10)
    (_e3 : w = (x + 1) % 10 + 6 + (x + c3) / 10)
    (_cut4 : (w + c4) / 10 = 0)
    (_e4 : z = (w + 1) % 10 + (w + c4) % 10)
    (_cut5 : (z + c5) / 10 = 1)
    (_e5 : u = z % 10 + (z + c5) % 10)
    (_end : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
      u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18) :
    (a = 0 ∧ (u = 10 ∨ u = 11 ∨ u = 13)) ∨
      (a = 1 ∧ (u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 3 ∧ (u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨
        u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 5 ∧ (u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 13 ∨
        u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 7 ∧ (u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨
        u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨ (a = 8 ∧ u = 9) := by
  have _tail := low_tail w z u c4 c5
    (six_growth_lower x w c3 _e3)
    _c4 _c5 _cut4 _e4 _cut5 _e5 _end
  have _incoming := incoming_b t x w c2 c3
    _t
    _x _c2 _c3 _cut2 _e2 _e3 (zero_cut_upper w c4 _cut4)
  have _early := early_four a v t c0 c1 _a _v _c0 _c1
    _cut0 _e0 _e1 (incoming_b_projection t w _incoming)
  exact join_four a t w u _early _incoming _tail

/-- Necessary correlated fifth tuple in the original initial-fourth 8 lane. -/
theorem initial_eight_fifth_tuple_cover
    (a v t x w z u c0 c1 c2 c3 c4 c5 : Nat)
    (_a : a ≤ 18) (_v : v ≤ 18) (_t : t ≤ 18)
    (_x : x ≤ 18) (_w : w ≤ 18)
    (_c0 : c0 ≤ 1) (_c1 : c1 ≤ 1) (_c2 : c2 ≤ 1)
    (_c3 : c3 ≤ 1) (_c4 : c4 ≤ 1) (_c5 : c5 ≤ 1)
    (_cut0 : (a + c0) / 10 = 1)
    (_e0 : v = a % 10 + (a + c0) % 10)
    (_e1 : t = (v + 1) % 10 + 7 + (v + c1) / 10)
    (_cut2 : (t + c2) / 10 = 1)
    (_e2 : x = (t + 1) % 10 + (t + c2) % 10)
    (_e3 : w = (x + 1) % 10 + 6 + (x + c3) / 10)
    (_cut4 : (w + c4) / 10 = 0)
    (_e4 : z = (w + 1) % 10 + (w + c4) % 10)
    (_cut5 : (z + c5) / 10 = 1)
    (_e5 : u = z % 10 + (z + c5) % 10)
    (_end : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
      u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18) :
    (a = 10 ∧ (u = 10 ∨ u = 11 ∨ u = 13)) ∨
      (a = 11 ∧ (u = 9 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 13 ∧ (u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨
        u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 15 ∧ (u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 13 ∨
        u = 14 ∨ u = 15 ∨ u = 16)) ∨
      (a = 17 ∧ (u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨
        u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16)) ∨ (a = 18 ∧ u = 9) := by
  have _tail := low_tail w z u c4 c5
    (six_growth_lower x w c3 _e3)
    _c4 _c5 _cut4 _e4 _cut5 _e5 _end
  have _incoming := incoming_b t x w c2 c3
    _t
    _x _c2 _c3 _cut2 _e2 _e3 (zero_cut_upper w c4 _cut4)
  have _early := early_eight a v t c0 c1 _a _v _c0 _c1
    _cut0 _e0 _e1 (incoming_b_projection t w _incoming)
  exact join_eight a t w u _early _incoming _tail

/-- Necessary correlated fifth tuple in the original initial-fourth 9 lane. -/
theorem initial_nine_fifth_tuple_cover
    (a v t x w z u c0 c1 c2 c3 c4 c5 : Nat)
    (_a : a ≤ 18) (_v : v ≤ 18) (_t : t ≤ 18)
    (_x : x ≤ 18) (_w : w ≤ 18)
    (_c0 : c0 ≤ 1) (_c1 : c1 ≤ 1) (_c2 : c2 ≤ 1)
    (_c3 : c3 ≤ 1) (_c4 : c4 ≤ 1) (_c5 : c5 ≤ 1)
    (_cut0 : (a + c0) / 10 = 0)
    (_e0 : v = a % 10 + (a + c0) % 10)
    (_e1 : t = (v + 1) % 10 + 8 + (v + c1) / 10)
    (_cut2 : (t + c2) / 10 = 1)
    (_e2 : x = (t + 1) % 10 + (t + c2) % 10)
    (_e3 : w = (x + 1) % 10 + 8 + (x + c3) / 10)
    (_cut4 : (w + c4) / 10 = 1)
    (_e4 : z = (w + 1) % 10 + (w + c4) % 10)
    (_cut5 : (z + c5) / 10 = 1)
    (_e5 : u = (z + 1) % 10 + (z + c5) % 10)
    (_end : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
      u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18) :
    (a = 1 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) ∨
      (a = 2 ∧ (u = 7 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 13 ∨ u = 14)) ∨
      (a = 4 ∧ (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10)) ∨
      (a = 6 ∧ (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10 ∨
        u = 11 ∨ u = 13 ∨ u = 14)) ∨
      (a = 8 ∧ (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9 ∨ u = 10)) ∨
      (a = 9 ∧ (u = 11 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 18)) := by
  have _tail := high_tail w z u c4 c5 _w _c4 _c5
    _cut4 _e4 _cut5 _e5 _end
  have _incoming := incoming_c t x w c2 c3 _t _x _c2 _c3
    _cut2 _e2 _e3 (high_tail_lower w u _tail)
  have _early := early_nine a v t c0 c1 _a _v _c0 _c1
    _cut0 _e0 _e1 (incoming_c_projection t w _incoming)
  exact join_nine a t w u _early _incoming _tail

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.future_fifth_support
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_two_fifth_tuple_cover
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_six_fifth_tuple_cover
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_four_fifth_tuple_cover
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_eight_fifth_tuple_cover
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_nine_fifth_tuple_cover

end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic
