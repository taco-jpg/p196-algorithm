import Lean

set_option warningAsError true

namespace Fusion196.RankFingerprintFF

/-- Local exact decimal equations at ordinary reflected pairs 0 through H.
l is the carry from the units side and u from the leading side. -/
structure Ports (q p : Nat → Int) (H : Nat) where
  l : Nat → Int
  u : Nat → Int
  lzero : l 0 = 0
  lbit : ∀ i, 0 ≤ l i ∧ l i ≤ 1
  ubit : ∀ i, 0 ≤ u i ∧ u i ≤ 1
  low : ∀ i, i ≤ H → 0 ≤ q i + l i - 10*l (i+1) ∧ q i + l i - 10*l (i+1) ≤ 9
  high : ∀ i, i ≤ H → 0 ≤ q i + u (i+1) - 10*u i ∧ q i + u (i+1) - 10*u i ≤ 9
  pair : ∀ i, i ≤ H → p i = 2*q i + l i + u (i+1) - 10*(l (i+1) + u i)

/-- Strict low packets clear both outgoing carries. -/
theorem clear {q p : Nat → Int} {H i : Nat} (d : Ports q p H)
    (hi : i ≤ H) (hq : q i ≤ 8) : d.l (i+1) = 0 ∧ d.u i = 0 := by
  have a := d.low i hi
  have b := d.high i hi
  have c := d.lbit i
  have e := d.ubit (i+1)
  have f := d.lbit (i+1)
  have g := d.ubit i
  omega

/-- Strict high packets set both outgoing carries. -/
theorem setHigh {q p : Nat → Int} {H i : Nat} (d : Ports q p H)
    (hi : i ≤ H) (hq : 10 ≤ q i) : d.l (i+1) = 1 ∧ d.u i = 1 := by
  have a := d.low i hi
  have b := d.high i hi
  have c := d.lbit i
  have e := d.ubit (i+1)
  have f := d.lbit (i+1)
  have g := d.ubit i
  omega

/-- Under strict lows on neighboring cells no incoming carry remains. -/
theorem quiet {q p : Nat → Int} {H i : Nat} (d : Ports q p H)
    (hi : i+1 ≤ H) (hq : q i ≤ 8)
    (hprev : i = 0 ∨ q (i-1) ≤ 8) (hnext : q (i+1) ≤ 8) :
    p i = 2*q i := by
  have c := clear d (show i ≤ H by omega) hq
  have e := (clear d hi hnext).2
  have a : d.l i = 0 := by
    rcases hprev with h | h
    · subst i
      exact d.lzero
    · by_cases z : i = 0
      · simpa [z] using d.lzero
      · have x := (clear d (show i-1 ≤ H by omega) h).1
        have eq : i-1+1 = i := by omega
        rwa [eq] at x
  have f := d.pair i (by omega)
  omega

/-- A strict high stock retains raw18 if both adjacent cells are high. -/
theorem stock {q p : Nat → Int} {H i : Nat} (d : Ports q p H)
    (hi : i+1 ≤ H) (hz : 0 < i) (hq : q i = 18)
    (hp : 10 ≤ q (i-1)) (hn : 10 ≤ q (i+1)) :
    p i = 18 := by
  have a := (setHigh d (show i-1 ≤ H by omega) hp).1
  have eq : i-1+1 = i := by omega
  rw [eq] at a
  have b := setHigh d (show i ≤ H by omega) (by omega)
  have c := (setHigh d hi hn).2
  have e := d.pair i (by omega)
  omega

/-- First edge of a high stock adjacent to a strict low: outward high fill,
but inward low carry has not yet arrived. -/
theorem enterStock {q p : Nat → Int} {H i : Nat} (d : Ports q p H)
    (hi : i+1 ≤ H) (hz : 0 < i) (hq : 10 ≤ q i)
    (hp : q (i-1) ≤ 8) (hn : 10 ≤ q (i+1)) :
    p i = 2*q i - 19 := by
  have a := (clear d (show i-1 ≤ H by omega) hp).1
  have eq : i-1+1 = i := by omega
  rw [eq] at a
  have b := setHigh d (show i ≤ H by omega) hq
  have c := (setHigh d hi hn).2
  have e := d.pair i (by omega)
  omega

/-- Last strict-low pair adjacent to a high stock. -/
theorem beforeStock {q p : Nat → Int} {H i : Nat} (d : Ports q p H)
    (hi : i+1 ≤ H) (hz : 0 < i) (hq : q i ≤ 8)
    (hp : q (i-1) ≤ 8) (hn : 10 ≤ q (i+1)) :
    p i = 2*q i + 1 := by
  have a := (clear d (show i-1 ≤ H by omega) hp).1
  have eq : i-1+1 = i := by omega
  rw [eq] at a
  have b := clear d (show i ≤ H by omega) hq
  have c := (setHigh d hi hn).2
  have e := d.pair i (by omega)
  omega

/-- Innermost certified strict high pair, without an assumption about
the following pair or the true center. -/
theorem contact {q p : Nat → Int} {H : Nat} (d : Ports q p H)
    (hz : 0 < H) (hq : 10 ≤ q H) (hp : 10 ≤ q (H-1)) :
    p H = 2*q H - 19 + d.u (H+1) := by
  have a := (setHigh d (show H-1 ≤ H by omega) hp).1
  have eq : H-1+1 = H := by omega
  rw [eq] at a
  have b := setHigh d (show H ≤ H by omega) hq
  have e := d.pair H (by omega)
  omega

/-- Source exterior from rank_alias_rigidity.md, with the actual
16/17 contact sharpened. The physical derivation is separate. -/
structure Initial (q : Nat → Int) (m H : Nat) : Prop where
  left0 : q 0 = 1
  left1 : q 1 = 1
  zeros : ∀ i, 2 ≤ i → i < m-1 → q i = 0
  before : q (m-1) = 1
  marker : q m = 10
  stock : ∀ i, m < i → i < H → q i = 18
  contact : 16 ≤ q H ∧ q H ≤ 17

/-- First flat row. -/
structure First (q : Nat → Int) (m H : Nat) : Prop where
  left0 : q 0 = 2
  left1 : q 1 = 2
  zeros : ∀ i, 2 ≤ i → i < m-1 → q i = 0
  before : q (m-1) = 3
  marker : q m = 1
  stock : ∀ i, m < i → i < H → q i = 18
  contact : 13 ≤ q H ∧ q H ≤ 16

/-- Second flat row. -/
structure Second (q : Nat → Int) (m H : Nat) : Prop where
  left0 : q 0 = 4
  left1 : q 1 = 4
  zeros : ∀ i, 2 ≤ i → i < m-1 → q i = 0
  before : q (m-1) = 6
  marker : q m = 3
  entry : q (m+1) = 17
  stock : ∀ i, m+1 < i → i < H → q i = 18
  contact : 7 ≤ q H ∧ q H ≤ 14

theorem initialLow {q : Nat → Int} {m H i : Nat} (a : Initial q m H)
    (hi : i < m) : q i ≤ 8 := by
  by_cases h0 : i = 0
  · subst i
    rw [a.left0]
    omega
  by_cases h1 : i = 1
  · subst i
    rw [a.left1]
    omega
  by_cases he : i = m-1
  · rw [he, a.before]
    omega
  rw [a.zeros i (by omega) (by omega)]
  omega

theorem initialHigh {q : Nat → Int} {m H i : Nat} (a : Initial q m H)
    (hi : m ≤ i) (hh : i ≤ H) : 10 ≤ q i := by
  by_cases he : i = m
  · rw [he, a.marker]
    omega
  by_cases he : i = H
  · rw [he]
    have b := a.contact
    omega
  rw [a.stock i (by omega) (by omega)]
  omega

theorem firstLow {q : Nat → Int} {m H i : Nat} (a : First q m H)
    (hi : i ≤ m) : q i ≤ 8 := by
  by_cases h0 : i = 0
  · subst i
    rw [a.left0]
    omega
  by_cases h1 : i = 1
  · subst i
    rw [a.left1]
    omega
  by_cases he : i = m-1
  · rw [he, a.before]
    omega
  by_cases he : i = m
  · rw [he, a.marker]
    omega
  rw [a.zeros i (by omega) (by omega)]
  omega

theorem firstHigh {q : Nat → Int} {m H i : Nat} (a : First q m H)
    (hi : m < i) (hh : i ≤ H) : 10 ≤ q i := by
  by_cases he : i = H
  · rw [he]
    have b := a.contact
    omega
  rw [a.stock i hi (by omega)]
  omega

theorem first_row {q p : Nat → Int} {m H : Nat}
    (hm : 3 ≤ m) (hH : m+2 < H) (a : Initial q m H) (d : Ports q p H) :
    First p m H := by
  have quiet' : ∀ i, i < m-1 → p i = 2*q i := by
    intro i hi
    apply quiet d (by omega) (initialLow a (by omega))
    · right
      exact initialLow a (by omega)
    · exact initialLow a (by omega)
  have h0 := quiet' 0 (by omega)
  have h1 := quiet' 1 (by omega)
  have b := beforeStock d (i:=m-1) (by omega) (by omega)
    (initialLow a (by omega)) (initialLow a (by omega)) (initialHigh a (by omega) (by omega))
  have e := enterStock d (i:=m) (by omega) (by omega)
    (initialHigh a (by omega) (by omega)) (initialLow a (by omega))
    (initialHigh a (by omega) (by omega))
  have con := contact d (by omega) (initialHigh a (by omega) (by omega))
    (initialHigh a (by omega) (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.left0] at h0
    omega
  · rw [a.left1] at h1
    omega
  · intro i hi hj
    rw [quiet' i hj, a.zeros i hi hj] <;> omega
  · rw [a.before] at b
    omega
  · rw [a.marker] at e
    omega
  · intro i hi hj
    exact stock d (by omega) (by omega) (a.stock i hi hj)
      (initialHigh a (by omega) (by omega)) (initialHigh a (by omega) (by omega))
  · have h := a.contact
    have t := d.ubit (H+1)
    omega

theorem second_row {q p : Nat → Int} {m H : Nat}
    (hm : 3 ≤ m) (hH : m+2 < H) (a : First q m H) (d : Ports q p H) :
    Second p m H := by
  have quiet' : ∀ i, i < m → p i = 2*q i := by
    intro i hi
    apply quiet d (by omega) (firstLow a (by omega))
    · right
      exact firstLow a (by omega)
    · exact firstLow a (by omega)
  have h0 := quiet' 0 (by omega)
  have h1 := quiet' 1 (by omega)
  have b := beforeStock d (i:=m) (by omega) (by omega)
    (firstLow a (by omega)) (firstLow a (by omega)) (firstHigh a (by omega) (by omega))
  have e := enterStock d (i:=m+1) (by omega) (by omega)
    (firstHigh a (by omega) (by omega)) (firstLow a (by omega))
    (firstHigh a (by omega) (by omega))
  have con := contact d (by omega) (firstHigh a (by omega) (by omega))
    (firstHigh a (by omega) (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.left0] at h0
    omega
  · rw [a.left1] at h1
    omega
  · intro i hi hj
    rw [quiet' i (by omega), a.zeros i hi hj] <;> omega
  · rw [quiet' (m-1) (by omega), a.before]
    omega
  · rw [a.marker] at b
    omega
  · rw [a.stock (m+1) (by omega) (by omega)] at e
    omega
  · intro i hi hj
    exact stock d (by omega) (by omega) (a.stock i (by omega) hj)
      (firstHigh a (by omega) (by omega)) (firstHigh a (by omega) (by omega))
  · have h := a.contact
    have t := d.ubit (H+1)
    omega

theorem two_flat_rows {q p z : Nat → Int} {m H : Nat}
    (hm : 3 ≤ m) (hH : m+2 < H) (a : Initial q m H)
    (d : Ports q p H) (e : Ports p z H) : First p m H ∧ Second z m H := by
  have b := first_row hm hH a d
  exact ⟨b,second_row hm hH b e⟩

end Fusion196.RankFingerprintFF

#print axioms Fusion196.RankFingerprintFF.two_flat_rows
