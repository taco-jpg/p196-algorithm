import P196.FoldedCarryTransducer.Definitions

namespace Fusion196.TemporalPortCharge
open Agent107.FoldedTransducer

def delayed (s : State) : Int :=
  if s.overflow = 0 then 0 else s.delay

def left (s : State) : Int :=
  (s.low : Int) - 10 * (s.high : Int) + delayed s

def right (s : State) : Int :=
  (s.high : Int) - 10 * (s.low : Int) - delayed s

def bits (s : State) : Int := (s.low : Int) + (s.high : Int)

/-- One unified affine law for the genuine F and G transitions. -/
theorem emit_affine (s t : State) (q : Nat)
    (hW : Transition s q t)
    (hD : s.overflow ≠ 0 → 0 ≤ s.delay) :
    (emit s q t.high : Int) =
      2*(q : Int) + left s + right t := by
  have hLow : t.low = (q+s.low)/10 := by
    have h := congrArg State.low hW.2.2.2.2
    simpa [nextState] using h
  have hHigh := hW.2.2.2.1
  have hG : t.overflow = s.overflow := by
    have h := congrArg State.overflow hW.2.2.2.2
    simpa [nextState] using h
  by_cases hg : s.overflow = 0
  · have ht : t.overflow = 0 := by omega
    simp [emit, left, right, delayed, hg, ht]
    omega
  · have ht : t.overflow ≠ 0 := by omega
    have hd : t.delay = Int.ofNat ((q+t.high)%10) := by
      have h := congrArg State.delay hW.2.2.2.2
      simpa [nextState,hg] using h
    have hs := hD hg
    have hs' : (s.delay.toNat : Int) = s.delay := by omega
    simp [emit, left, right, delayed, hg, ht, hd]
    omega

def packed (f : State → Int) (p : Nat → State) : Nat → Int
  | 0 => 0
  | n+1 => 2 * packed f p n + f (p n)

def scale (x : Int) : Nat → Int
  | 0 => x
  | n+1 => 2 * scale x n

theorem packed_cancel (p : Nat → State) (n : Nat) :
    packed left p n + packed right p n = -9 * packed bits p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [packed,left,right,bits]
    omega

theorem column_telescope (p r : Nat → State) (q : Nat → Nat)
    (n : Nat)
    (hW : ∀ i, i<n → Transition (p i) (q i) (r i))
    (hE : ∀ i, i<n → emit (p i) (q i) (r i).high = q (i+1))
    (hD : ∀ i, i<n → (p i).overflow ≠ 0 → 0 ≤ (p i).delay) :
    (q n : Int) = scale (q 0 : Int) n + packed left p n + packed right r n := by
  induction n with
  | zero => simp [scale,packed]
  | succ n ih =>
    have h0 := ih (fun i hi => hW i (by omega))
      (fun i hi => hE i (by omega)) (fun i hi => hD i (by omega))
    have h1 := emit_affine (p n) (r n) (q n) (hW n (by omega)) (hD n (by omega))
    rw [hE n (by omega)] at h1
    simp only [scale,packed]
    omega

/-- Exact whole temporal return charge, at an arbitrary physical spatial cut. -/
theorem cyclic_port_charge (p r : Nat → State) (q : Nat → Nat)
    (n : Nat) (hc : q n=q 0)
    (hW : ∀ i, i<n → Transition (p i) (q i) (r i))
    (hE : ∀ i, i<n → emit (p i) (q i) (r i).high = q (i+1))
    (hD : ∀ i, i<n → (p i).overflow ≠ 0 → 0 ≤ (p i).delay) :
    packed left r n = packed left p n +
      (scale (q 0 : Int) n - (q 0 : Int)) - 9*packed bits r n := by
  have h := column_telescope p r q n hW hE hD
  rw [hc] at h
  have h0 := packed_cancel r n
  omega

theorem initial_left (g : Nat) (h : g ≤ 1) :
    left (initial g) = -9 * (g : Int) := by
  by_cases hg : g=0
  · simp [left,delayed,initial,hg]
  · have ho : g=1 := by omega
    simp [left,delayed,initial,ho]

theorem initial_packed_mod9 (g : Nat → Nat) (n : Nat)
    (h : ∀ i, i<n → g i≤1) :
    packed left (fun i => initial (g i)) n % 9 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 := ih (fun i hi=>h i (by omega))
    have h1 := initial_left (g n) (h n (by omega))
    simp only [packed]
    omega

/-- The T=12 exact return reader used in the seven formerly capped G4 calendars. -/
theorem mod9_return12 (p r : Nat → State) (q : Nat → Nat)
    (hc : q 12=q 0)
    (hW : ∀ i, i<12 → Transition (p i) (q i) (r i))
    (hE : ∀ i, i<12 → emit (p i) (q i) (r i).high = q (i+1))
    (hD : ∀ i, i<12 → (p i).overflow ≠ 0 → 0 ≤ (p i).delay)
    (hP : packed left p 12 % 9 = 0) :
    packed left r 12 % 9 = 0 := by
  have h := cyclic_port_charge p r q 12 hc hW hE hD
  simp only [scale] at h
  omega

#print axioms emit_affine
#print axioms cyclic_port_charge
#print axioms initial_packed_mod9
#print axioms mod9_return12

theorem scale_add (x : Int) (a b : Nat) :
    scale x (a+b) = scale (scale x a) b := by
  induction b with
  | zero => simp [scale]
  | succ b ih => simp [Nat.add_succ,scale,ih]

theorem scale6_mod9 (x : Int) : scale x 6 % 9=x%9 := by
  simp only [scale]
  omega

theorem scale6_mul_mod9 (x : Int) (k : Nat) :
    scale x (6*k)%9=x%9 := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [Nat.mul_succ,scale_add,scale6_mod9,ih]

theorem cyclic_mod9_return (p r : Nat → State) (q : Nat → Nat)
    (k : Nat) (hc : q (6*k)=q 0)
    (hW : ∀ i, i<6*k → Transition (p i) (q i) (r i))
    (hE : ∀ i, i<6*k → emit (p i) (q i) (r i).high = q (i+1))
    (hD : ∀ i, i<6*k → (p i).overflow ≠ 0 → 0 ≤ (p i).delay)
    (hP : packed left p (6*k) % 9 = 0) :
    packed left r (6*k) % 9 = 0 := by
  have h := cyclic_port_charge p r q (6*k) hc hW hE hD
  have hm := scale6_mul_mod9 (q 0 : Int) k
  omega

theorem packed_congr (f : State→Int) (p r : Nat→State) (n : Nat)
    (h : ∀ t, t<n → p t=r t) : packed f p n=packed f r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [packed]
    rw [ih (fun t ht=>h t (by omega)),h n (by omega)]

/-- Nonlocal period charge across every true physical column of a repeated
prefix. No assumption of a periodic complete word is needed: only the
endpoint q prefixes coincide after a multiple of six actual clocks. -/
theorem repeated_prefix_mod9
    (p : Nat→Nat→State) (q : Nat→Nat→Nat) (g : Nat→Nat)
    (k K : Nat)
    (hInit : ∀ t, t<6*k → p t 0=initial (g t))
    (hG : ∀ t, t<6*k → g t≤1)
    (hW : ∀ t, t<6*k → ∀ i, i<K → Transition (p t i) (q t i) (p t (i+1)))
    (hE : ∀ t, t<6*k → ∀ i, i<K → emit (p t i) (q t i) (p t (i+1)).high = q (t+1) i)
    (hD : ∀ t, t<6*k → ∀ i, i<K → (p t i).overflow≠0 → 0≤(p t i).delay)
    (hRepeat : ∀ i, i<K → q (6*k) i=q 0 i) :
    ∀ i, i≤K → packed left (fun t=>p t i) (6*k)%9=0 := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [packed_congr left (fun t=>p t 0) (fun t=>initial (g t)) (6*k) hInit]
    exact initial_packed_mod9 g (6*k) hG
  | succ i ih =>
    intro hi
    exact cyclic_mod9_return (fun t=>p t i) (fun t=>p t (i+1)) (fun t=>q t i) k
      (hRepeat i (by omega))
      (fun t ht=>hW t ht i (by omega))
      (fun t ht=>hE t ht i (by omega))
      (fun t ht=>hD t ht i (by omega))
      (ih (by omega))

#print axioms repeated_prefix_mod9

end Fusion196.TemporalPortCharge

