import P196.Direct196Overflow.Foundation

/-!
A source-only arithmetic obstruction to a common affine ranking on nineteen
saved mask7 prefix edges at depths23 and24. The separate JSON contains the
exact cached paths and original Transition/emission checks.

This module proves the integer vector identity and its linear consequence.
It does not assert physical centre completion or actual196 reachability.
-/
namespace Direct196Overflow.AZeroAffineRankObstruction
set_option autoImplicit false
set_option Elab.async false

private def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

private theorem sumInt_zero (n : Nat) :
    sumInt (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih, Int.add_zero]

private theorem sumInt_add (f g : Nat → Int) (n : Nat) :
    sumInt (fun i => f i + g i) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumInt, ih]
      omega

private theorem sumInt_mul (a : Int) (f : Nat → Int) (n : Nat) :
    sumInt (fun i => a * f i) n = a * sumInt f n := by
  induction n with
  | zero => simp only [sumInt, Int.mul_zero]
  | succ n ih => simp only [sumInt, ih, Int.mul_add]

private theorem sumInt_congr (f g : Nat → Int) :
    ∀ n, (∀ i, i < n → f i = g i) → sumInt f n = sumInt g n
  | 0, _ => rfl
  | n + 1, h => by
      change sumInt f n + f n = sumInt g n + g n
      rw [sumInt_congr f g n (by intro i hi; exact h i (by omega)),
        h n (by omega)]

private theorem sumInt_swap (f : Nat → Nat → Int) (m n : Nat) :
    sumInt (fun i => sumInt (fun j => f i j) n) m =
      sumInt (fun j => sumInt (fun i => f i j) m) n := by
  induction m with
  | zero =>
      change 0 = sumInt (fun _ => 0) n
      exact (sumInt_zero n).symm
  | succ m ih =>
      change
        sumInt (fun i => sumInt (fun j => f i j) n) m +
          sumInt (fun j => f m j) n =
        sumInt (fun j => sumInt (fun i => f i j) m + f m j) n
      rw [ih, sumInt_add]

/-- Coordinate order is low/high/delay for R,P,L,K,J,I,H,G,F,E.
Each row is source minus target for one saved edge. -/
def deltaRows : List (List Int) :=
  [
    [0,0,0,0,0,3,0,0,0,1,-1,0,-1,1,0,0,0,0,0,1,-4,0,0,0,0,0,0,0,0,0],
    [1,0,9,-1,0,-1,1,0,0,0,0,0,0,-1,0,1,0,0,0,0,5,0,0,0,0,0,0,0,0,0],
    [-1,1,9,0,0,-1,1,-1,0,-1,0,0,-1,0,0,0,1,0,-1,0,6,0,0,0,0,0,0,0,0,0],
    [-1,1,9,0,0,-1,1,0,0,-1,0,0,-1,1,0,0,0,0,0,-1,4,0,0,0,0,0,0,0,0,0],
    [0,0,-5,0,0,-5,0,0,0,-1,1,0,1,0,0,0,0,0,1,-1,3,0,0,0,0,0,0,0,0,0],
    [0,0,-5,0,-1,-6,0,0,0,-1,1,0,1,0,0,0,0,0,1,-1,3,0,0,0,0,0,0,0,0,0],
    [0,0,-5,0,0,-5,0,-1,0,-1,1,0,1,0,0,0,-1,0,0,0,5,0,0,0,0,0,0,0,0,0],
    [0,-1,-6,0,-1,-6,0,-1,0,-1,1,0,1,0,0,0,-1,0,0,0,5,0,0,0,0,0,0,0,0,0],
    [0,-1,-4,1,-1,5,-1,0,0,0,-1,0,0,1,0,-1,1,0,0,-1,4,0,0,0,0,0,0,0,0,0],
    [-1,0,-3,1,-1,4,-1,1,0,0,-1,0,0,1,0,-1,0,0,-1,0,6,0,0,0,0,0,0,0,0,0],
    [-1,1,3,-1,1,4,0,0,0,0,1,0,1,0,0,1,0,0,0,-1,-6,0,0,0,0,0,0,0,0,0],
    [0,0,4,1,0,-2,1,0,0,-1,0,0,-1,0,0,0,-1,0,1,-1,-7,0,0,0,0,0,0,0,0,0],
    [0,0,-6,0,0,4,0,0,0,1,-1,0,0,-1,0,-1,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [1,0,3,0,0,3,0,0,0,1,0,0,0,0,0,-1,1,0,-1,0,1,0,1,0,0,0,0,0,0,0],
    [0,0,4,0,0,3,0,0,0,1,0,0,0,0,0,-1,1,0,-1,0,1,0,1,0,0,0,0,0,0,0],
    [-1,1,-8,1,0,1,-1,1,0,0,1,0,0,1,0,1,-1,0,0,1,-4,0,0,0,0,0,0,0,0,0],
    [1,0,1,-1,1,-5,-1,1,0,1,-1,0,0,-1,0,-1,0,0,0,0,-5,0,0,0,0,0,0,0,0,0],
    [-1,0,-5,1,0,4,0,0,0,0,-1,0,-1,0,0,0,1,0,0,1,1,0,-1,0,0,0,0,0,0,0],
    [0,-1,2,0,0,5,0,0,0,0,-1,0,-1,0,0,0,1,0,0,1,1,0,-1,0,0,0,0,0,0,0]
  ]

def weights : List Int :=
  [9475,13865,59,565,1107,4887,10092,7713,5676,1074,9722,9051,459,5341,8571,7162,9628,10252,4119]

def edgeDelta (i j : Nat) : Int := ((deltaRows.getD i []).getD j 0)

def edgeWeight (i : Nat) : Int := weights.getD i 0

def linearDelta (a : Nat → Int) (i : Nat) : Int :=
  sumInt (fun j => a j * edgeDelta i j) 30

def combinedDelta (j : Nat) : Int :=
  sumInt (fun i => edgeWeight i * edgeDelta i j) 19

/-- The nineteen positive integer weights cancel all thirty raw-port
coordinate differences exactly. No transition search is performed here. -/
theorem weighted_delta_zero (j : Fin 30) : combinedDelta j.val = 0 := by
  have h : ∀ k : Fin 30, combinedDelta k.val = 0 := by decide +kernel
  exact h j

private theorem weighted_linear_delta (a : Nat → Int) :
    sumInt (fun i => edgeWeight i * linearDelta a i) 19 =
      sumInt (fun j => a j * combinedDelta j) 30 := by
  calc
    _ = sumInt (fun i =>
        sumInt (fun j => edgeWeight i * (a j * edgeDelta i j)) 30) 19 := by
      apply sumInt_congr
      intro i _hi
      exact (sumInt_mul (edgeWeight i) (fun j => a j * edgeDelta i j) 30).symm
    _ = sumInt (fun j =>
        sumInt (fun i => edgeWeight i * (a j * edgeDelta i j)) 19) 30 :=
      sumInt_swap (fun i j => edgeWeight i * (a j * edgeDelta i j)) 19 30
    _ = sumInt (fun j => a j * combinedDelta j) 30 := by
      apply sumInt_congr
      intro j _hj
      calc
        _ = sumInt (fun i => a j * (edgeWeight i * edgeDelta i j)) 19 := by
          apply sumInt_congr
          intro i _hi
          rw [← Int.mul_assoc, Int.mul_comm (edgeWeight i) (a j), Int.mul_assoc]
        _ = a j * combinedDelta j :=
          sumInt_mul (a j) (fun i => edgeWeight i * edgeDelta i j) 19

/-- No integer affine functional of all thirty raw carry/delay coordinates
strictly decreases on every one of the nineteen saved edges. An affine
constant cancels from each edge difference. -/
theorem no_strict_integer_affine_rank (a : Nat → Int) :
    ¬ (∀ i, i < 19 → 0 < linearDelta a i) := by
  intro h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h16 := h 16 (by decide)
  have h17 := h 17 (by decide)
  have h18 := h 18 (by decide)
  have hp : 0 < sumInt (fun i => edgeWeight i * linearDelta a i) 19 := by
    change 0 < (((((((((((((((((((0 + 9475 * linearDelta a 0) + 13865 * linearDelta a 1) + 59 * linearDelta a 2) + 565 * linearDelta a 3) + 1107 * linearDelta a 4) + 4887 * linearDelta a 5) + 10092 * linearDelta a 6) + 7713 * linearDelta a 7) + 5676 * linearDelta a 8) + 1074 * linearDelta a 9) + 9722 * linearDelta a 10) + 9051 * linearDelta a 11) + 459 * linearDelta a 12) + 5341 * linearDelta a 13) + 8571 * linearDelta a 14) + 7162 * linearDelta a 15) + 9628 * linearDelta a 16) + 10252 * linearDelta a 17) + 4119 * linearDelta a 18)
    omega
  have hz : sumInt (fun j => a j * combinedDelta j) 30 = 0 := by
    calc
      _ = sumInt (fun _ => 0) 30 := by
        apply sumInt_congr
        intro j hj
        rw [weighted_delta_zero ⟨j,hj⟩, Int.mul_zero]
      _ = 0 := sumInt_zero 30
  have he := weighted_linear_delta a
  omega

#print axioms weighted_delta_zero
#print axioms no_strict_integer_affine_rank

end Direct196Overflow.AZeroAffineRankObstruction
