import P196.DigitCarry.Charges.FoldedWordsMod11.Gates

/-! Exact quantifier-preserving formalization of the R33 and S42 paper gates.
All conclusions concern alternating residues of literal words, not existence
of an orbit satisfying the gate or an all-time decimal Lychrel certificate.
-/

namespace PaperMod11

open Agent2Exterior

def rooted (B W J U C : List Nat) (q k : Nat) : List Nat :=
  folded ((B ++ copies W q) ++ J ++ copies U k) C

theorem rooted_even_centre (B W J U C : List Nat)
    (hC : C.reverse = C) (heven : C.length % 2 = 0) (q k : Nat) :
    alternatingSum (rooted B W J U C q k) = 0 :=
  folded_even _ _ hC heven

theorem rooted_odd_band_gate (B W J U C : List Nat)
    (hB : alternatingSum B % 11 = 0) (hW : alternatingSum W % 11 = 0)
    (hC : C.length % 2 = 1) (hU : U.length % 2 = 1) (q k : Nat) :
    alternatingSum (rooted B W J U C q k) % 11 = 0 ↔
      oddGate (alternatingSum J) (alternatingSum U) (alternatingSum C)
        (paritySign J.length) k % 11 = 0 := by
  unfold rooted
  rw [strip_root_gate _ _ _ _ (root_prefix_zero_mod11 B W hB hW q) hC,
    alternating_copies_odd U hU k, sign_copies_odd U hU k, paritySign_mod k]
  by_cases hk : k % 2 = 0 <;>
    simp [oddGate, hk, Int.sub_eq_add_neg]

theorem rooted_even_band_gate (B W J U C : List Nat)
    (hB : alternatingSum B % 11 = 0) (hW : alternatingSum W % 11 = 0)
    (hC : C.length % 2 = 1) (hU : U.length % 2 = 0) (q k : Nat) :
    alternatingSum (rooted B W J U C q k) % 11 = 0 ↔
      evenGate (alternatingSum J) (alternatingSum U) (alternatingSum C)
        (paritySign J.length) k % 11 = 0 := by
  unfold rooted
  rw [strip_root_gate _ _ _ _ (root_prefix_zero_mod11 B W hB hW q) hC,
    alternating_copies_even U hU k, sign_copies_even U hU k,
    evenGate_expansion]
  simp

/-- S42BandParityMod11: exact iff for every independent q and k, odd band. -/
theorem all_widths_odd_band_iff (B W J U C : List Nat)
    (hB : alternatingSum B % 11 = 0) (hW : alternatingSum W % 11 = 0)
    (hC : C.length % 2 = 1) (hU : U.length % 2 = 1) :
    (∀ q k : Nat, alternatingSum (rooted B W J U C q k) % 11 = 0) ↔
      (alternatingSum U - alternatingSum C) % 11 = 0 ∧
      (2 * alternatingSum J + paritySign J.length * alternatingSum C) % 11 = 0 := by
  constructor
  · intro h
    apply (odd_all_iff _ _ _ _ (paritySign_cases J.length)).mp
    intro k
    exact (rooted_odd_band_gate B W J U C hB hW hC hU 0 k).mp (h 0 k)
  · intro h q k
    apply (rooted_odd_band_gate B W J U C hB hW hC hU q k).mpr
    exact (odd_all_iff _ _ _ _ (paritySign_cases J.length)).mpr h k

/-- S42BandParityMod11: exact iff for every independent q and k, even band. -/
theorem all_widths_even_band_iff (B W J U C : List Nat)
    (hB : alternatingSum B % 11 = 0) (hW : alternatingSum W % 11 = 0)
    (hC : C.length % 2 = 1) (hU : U.length % 2 = 0) :
    (∀ q k : Nat, alternatingSum (rooted B W J U C q k) % 11 = 0) ↔
      alternatingSum U % 11 = 0 ∧
      (2 * alternatingSum J + paritySign J.length * alternatingSum C) % 11 = 0 := by
  constructor
  · intro h
    apply (even_all_iff _ _ _ _ (paritySign_cases J.length)).mp
    intro k
    exact (rooted_even_band_gate B W J U C hB hW hC hU 0 k).mp (h 0 k)
  · intro h q k
    apply (rooted_even_band_gate B W J U C hB hW hC hU q k).mpr
    exact (even_all_iff _ _ _ _ (paritySign_cases J.length)).mpr h k

/-- Odd band and even mode increment: only the starting parity is reachable. -/
theorem progression_odd_band_even_increment (B W J U C : List Nat)
    (hB : alternatingSum B % 11 = 0) (hW : alternatingSum W % 11 = 0)
    (hC : C.length % 2 = 1) (hU : U.length % 2 = 1)
    (k0 d : Nat) (hd : d % 2 = 0) :
    (∀ q n : Nat, alternatingSum (rooted B W J U C q (k0 + d * n)) % 11 = 0) ↔
      oddGate (alternatingSum J) (alternatingSum U) (alternatingSum C)
        (paritySign J.length) k0 % 11 = 0 := by
  constructor
  · intro h
    apply (odd_progression_even_iff _ _ _ _ k0 d hd).mp
    intro n
    exact (rooted_odd_band_gate B W J U C hB hW hC hU 0 _).mp (h 0 n)
  · intro h q n
    apply (rooted_odd_band_gate B W J U C hB hW hC hU q _).mpr
    exact (odd_progression_even_iff _ _ _ _ k0 d hd).mpr h n

/-- Odd band and odd mode increment: both parities force both equations. -/
theorem progression_odd_band_odd_increment (B W J U C : List Nat)
    (hB : alternatingSum B % 11 = 0) (hW : alternatingSum W % 11 = 0)
    (hC : C.length % 2 = 1) (hU : U.length % 2 = 1)
    (k0 d : Nat) (hd : d % 2 = 1) :
    (∀ q n : Nat, alternatingSum (rooted B W J U C q (k0 + d * n)) % 11 = 0) ↔
      (alternatingSum U - alternatingSum C) % 11 = 0 ∧
      (2 * alternatingSum J + paritySign J.length * alternatingSum C) % 11 = 0 := by
  constructor
  · intro h
    apply (odd_progression_odd_iff _ _ _ _ (paritySign_cases J.length) k0 d hd).mp
    intro n
    exact (rooted_odd_band_gate B W J U C hB hW hC hU 0 _).mp (h 0 n)
  · intro h q n
    apply (rooted_odd_band_gate B W J U C hB hW hC hU q _).mpr
    exact (odd_progression_odd_iff _ _ _ _ (paritySign_cases J.length) k0 d hd).mpr h n

/-- Even band: an affine progression imposes its base equation and slope equation. -/
theorem progression_even_band (B W J U C : List Nat)
    (hB : alternatingSum B % 11 = 0) (hW : alternatingSum W % 11 = 0)
    (hC : C.length % 2 = 1) (hU : U.length % 2 = 0)
    (k0 d : Nat) :
    (∀ q n : Nat, alternatingSum (rooted B W J U C q (k0 + d * n)) % 11 = 0) ↔
      evenGate (alternatingSum J) (alternatingSum U) (alternatingSum C)
        (paritySign J.length) k0 % 11 = 0 ∧
      (2 * (d : Int) * alternatingSum U) % 11 = 0 := by
  constructor
  · intro h
    apply (even_progression_iff _ _ _ _ (paritySign_cases J.length) k0 d).mp
    intro n
    exact (rooted_even_band_gate B W J U C hB hW hC hU 0 _).mp (h 0 n)
  · intro h q n
    apply (rooted_even_band_gate B W J U C hB hW hC hU q _).mpr
    exact (even_progression_iff _ _ _ _ (paritySign_cases J.length) k0 d).mpr h n

def B34 : List Nat :=
  [10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,8,12,17,10,4,6,4,0,5]

def W9 : List Nat := [5,18,4,8,1,15,4,0,5]

theorem published_root_facts :
    B34.length = 34 ∧ W9.length = 9 ∧
    alternatingSum B34 % 11 = 0 ∧ alternatingSum W9 % 11 = 0 := by decide

/-- R33's concrete counterexample to applying odd-centre filters to even centres. -/
theorem r33_even_counterexample (q k : Nat) :
    alternatingSum (rooted B34 W9 [4] [9,2,16] [12,4,4,12] q k) = 0 ∧
    (alternatingSum [9,2,16] - alternatingSum [12,4,4,12]) % 11 ≠ 0 ∧
    (2 * alternatingSum [4] + paritySign [4].length *
      alternatingSum [12,4,4,12]) % 11 ≠ 0 := by
  refine ⟨rooted_even_centre _ _ _ _ _ (by decide) (by decide) q k, ?_⟩
  decide

/-- A nonzero even-band charge is permitted when the same mode advances by 11. -/
theorem eleven_increment_counterexample (q n : Nat) :
    alternatingSum (rooted B34 W9 [] [1,0] [0] q (11 * n)) % 11 = 0 ∧
    alternatingSum [1,0] % 11 ≠ 0 := by
  constructor
  · have h := (progression_even_band B34 W9 [] [1,0] [0]
      published_root_facts.2.2.1 published_root_facts.2.2.2
      (by decide) (by decide) 0 11).mpr (by decide)
    simpa using h q n
  · decide

#print axioms folded_odd
#print axioms folded_even
#print axioms all_widths_odd_band_iff
#print axioms all_widths_even_band_iff
#print axioms progression_odd_band_even_increment
#print axioms progression_odd_band_odd_increment
#print axioms progression_even_band
#print axioms r33_even_counterexample
#print axioms eleven_increment_counterexample

end PaperMod11
