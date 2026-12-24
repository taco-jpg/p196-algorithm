import Std

/-! Literal periodic binary carries in either direction. One nonnine
coefficient resets a carry, and deterministic propagation covers every
cell of the complete48-cycle. No particular anchor location is assumed. -/

namespace PaperSpatialWeightsMod198

def next48 (up : Bool) (i : Nat) : Nat := if up then (i+1)%48 else (i+47)%48

def CyclicCarry (up : Bool) (P c : Nat → Int) : Prop :=
  (∀ i,i<48 → c i=0 ∨ c i=1) ∧
    ∀ i,i<48 → c (next48 up i)=if P i+c i≥10 then 1 else 0

theorem next48_bound (up : Bool) (i : Nat) : next48 up i<48 := by
  cases up <;> exact Nat.mod_lt _ (by decide)

def advance48 (up : Bool) (k : Nat) : Nat → Nat
  | 0 => k
  | n+1 => next48 up (advance48 up k n)

theorem advance48_bound (up : Bool) (k : Nat) (hk : k<48) (n : Nat) :
    advance48 up k n<48 := by
  cases n with
  | zero => exact hk
  | succ n => exact next48_bound up _

theorem advance48_formula (up : Bool) (k : Nat) (hk : k<48) (n : Nat) :
    advance48 up k n=if up then (k+n)%48 else (k+47*n)%48 := by
  cases up with
  | false =>
    induction n with
    | zero => simpa only [advance48,Bool.false_eq_true,if_false,Nat.mul_zero,Nat.add_zero]
        using (Nat.mod_eq_of_lt hk).symm
    | succ n ih =>
      simp only [advance48,next48,Bool.false_eq_true,if_false,ih,Nat.mul_succ]
      omega
  | true =>
    induction n with
    | zero => simpa only [advance48,if_true,Nat.add_zero] using (Nat.mod_eq_of_lt hk).symm
    | succ n ih =>
      simp only [advance48,next48,if_true,ih]
      omega

def distance48 (up : Bool) (k j : Nat) : Nat :=
  if up then (j+48-k)%48 else (k+48-j)%48

theorem advance48_covers (up : Bool) (k j : Nat) (hk : k<48) (hj : j<48) :
    advance48 up k (distance48 up k j)=j := by
  rw [advance48_formula up k hk]
  cases up <;> simp only [distance48,Bool.false_eq_true,if_false,if_true] <;> omega

theorem binary_threshold_reset (x a b : Int) (hx : x≠9)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    (if x+a≥10 then (1:Int) else 0)=(if x+b≥10 then (1:Int) else 0) := by
  split <;> split <;> omega

theorem cyclicCarry_unique_at (up : Bool) (P c d : Nat → Int) (k : Nat)
    (hk : k<48) (hPk : P k≠9) (hc : CyclicCarry up P c) (hd : CyclicCarry up P d) :
    ∀ i,i<48 → c i=d i := by
  have hfirst : c (next48 up k)=d (next48 up k) := by
    rw [hc.2 k hk,hd.2 k hk]
    exact binary_threshold_reset (P k) (c k) (d k) hPk (hc.1 k hk) (hd.1 k hk)
  have hstep (i : Nat) (hi : i<48) (he : c i=d i) : c (next48 up i)=d (next48 up i) := by
    rw [hc.2 i hi,hd.2 i hi,he]
  have hall (n : Nat) : c (advance48 up (next48 up k) n)=d (advance48 up (next48 up k) n) := by
    induction n with
    | zero => exact hfirst
    | succ n ih => exact hstep _ (advance48_bound up _ (next48_bound up k) n) ih
  intro i hi
  have hh := hall (distance48 up (next48 up k) i)
  rwa [advance48_covers up _ i (next48_bound up k) hi] at hh

theorem cyclicCarry_unique (up : Bool) (P c d : Nat → Int)
    (hanchor : ∃ k,k<48 ∧ P k≠9) (hc : CyclicCarry up P c) (hd : CyclicCarry up P d) :
    ∀ i,i<48 → c i=d i := by
  obtain ⟨k,hk,hPk⟩ := hanchor
  exact cyclicCarry_unique_at up P c d k hk hPk hc hd

theorem threshold_quotient (x c : Int) (hx : 0≤x ∧ x≤18) (hc : c=0 ∨ c=1) :
    (x+c)/10=(if x+c≥10 then 1 else 0) := by
  split <;> omega

theorem cyclicCarry_quotient (up : Bool) (P c : Nat → Int)
    (hP : ∀ i,i<48 → 0≤P i ∧ P i≤18) (hc : CyclicCarry up P c) :
    ∀ i,i<48 → (P i+c i)/10=c (next48 up i) := by
  intro i hi
  rw [hc.2 i hi]
  exact threshold_quotient _ _ (hP i hi) (hc.1 i hi)

theorem cyclicCarry_iff_quotients (up : Bool) (P c : Nat → Int)
    (hP : ∀ i,i<48 → 0≤P i ∧ P i≤18)
    (hc : ∀ i,i<48 → c i=0 ∨ c i=1) :
    CyclicCarry up P c ↔ ∀ i,i<48 → (P i+c i)/10=c (next48 up i) := by
  constructor
  · exact cyclicCarry_quotient up P c hP
  · intro h
    refine ⟨hc,?_⟩
    intro i hi
    rw [← h i hi]
    exact threshold_quotient _ _ (hP i hi) (hc i hi)

end PaperSpatialWeightsMod198
