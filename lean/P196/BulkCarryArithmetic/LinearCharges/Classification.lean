import P196.BulkCarryArithmetic.LinearCharges.Cyclic

/-! The universal all-base/all-period/all-modulus geometric weight
classification. No bounded census is used. -/

namespace PaperBulkLinearCharges

def Cancellation (b M : Int) (m : Nat) (q : Nat → Int) : Prop :=
  ∀ i, i < m → Cong M (q i) (b * q (prev m i)) ∧
    Cong M (q i) (b * q (next m i))

def Seed (b M : Int) (m : Nat) (z : Int) : Prop :=
  Cong M (b ^ 2 * z) z ∧ Cong M (b ^ m * z) z

def Geometric (b M : Int) (m : Nat) (q : Nat → Int) (z : Int) : Prop :=
  (∀ i, i < m → Cong M (q i) (b ^ i * z)) ∧ Seed b M m z

theorem forward_weights {b M : Int} {m : Nat} {q : Nat → Int}
    (hm : 0 < m) (hq : Cancellation b M m q) (i : Nat) (hi : i < m) :
    Cong M (q (next m i)) (b * q i) := by
  have hh := (hq (next m i) (next_lt m i hm)).1
  rwa [prev_next m i hm hi] at hh

theorem forward_powers {b M : Int} {m : Nat} {q : Nat → Int}
    (hm : 0 < m) (hq : Cancellation b M m q) (n : Nat) :
    Cong M (q (n % m)) (b ^ n * q 0) := by
  induction n with
  | zero => simpa using Cong.refl M (q 0)
  | succ n ih =>
    have hs := forward_weights hm hq (n % m) (Nat.mod_lt n hm)
    have hn : next m (n % m) = (n + 1) % m := by simp [next, Nat.add_mod]
    rw [hn] at hs
    have hh := hs.trans (ih.mul_left b)
    have he : b * (b ^ n * q 0) = b ^ (n + 1) * q 0 := by
      rw [Int.pow_succ]
      ac_rfl
    rwa [he] at hh

theorem geometric_of_cancellation {b M : Int} {m : Nat} {q : Nat → Int}
    (hm : 0 < m) (hq : Cancellation b M m q) : Geometric b M m q (q 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simpa only [Nat.mod_eq_of_lt hi] using forward_powers hm hq i
  · have h0 := (hq 0 hm).2
    have h1 := (forward_weights hm hq 0 hm).mul_left b
    have hh := (h0.trans h1).symm
    simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc] using hh
  · have hh := (forward_powers hm hq m).symm
    simpa only [Nat.mod_self] using hh

theorem cancellation_of_geometric {b M z : Int} {m : Nat} {q : Nat → Int}
    (hm : 0 < m) (h : Geometric b M m q z) : Cancellation b M m q := by
  have hp (i : Nat) : b * (b ^ i * z) = b ^ (i + 1) * z := by
    rw [Int.pow_succ]
    ac_rfl
  have hf (i : Nat) (hi : i < m) : Cong M (q (next m i)) (b * q i) := by
    have hb := (h.1 i hi).mul_left b
    rw [hp i] at hb
    by_cases hn : i + 1 < m
    · rw [next_eq_of_lt m i hn]
      exact (h.1 (i + 1) hn).trans hb.symm
    · have he : i = m - 1 := by omega
      have hs : i + 1 = m := by omega
      rw [he, next_last m hm]
      have hz : Cong M (q 0) z := by simpa using h.1 0 hm
      rw [hs] at hb
      rw [he] at hb
      exact (hz.trans h.2.2.symm).trans hb.symm
  have htwo (i : Nat) (hi : i < m) : Cong M (b ^ 2 * q i) (q i) := by
    have hb := (h.1 i hi).mul_left (b ^ 2)
    have he : b ^ 2 * (b ^ i * z) = b ^ i * (b ^ 2 * z) := by ac_rfl
    rw [he] at hb
    exact (hb.trans (h.2.1.mul_left (b ^ i))).trans (h.1 i hi).symm
  intro i hi
  refine ⟨?_, ?_⟩
  · have hh := hf (prev m i) (prev_lt m i hm)
    rwa [next_prev m i hm hi] at hh
  · have hh := (hf i hi).mul_left b
    have he : b * (b * q i) = b ^ 2 * q i := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    rw [he] at hh
    exact (hh.trans (htwo i hi)).symm

theorem cancellation_iff_geometric (b M : Int) (m : Nat) (q : Nat → Int) (hm : 0 < m) :
    Cancellation b M m q ↔ Geometric b M m q (q 0) :=
  ⟨geometric_of_cancellation hm, cancellation_of_geometric hm⟩

theorem cancellation_iff_exists_seed (b M : Int) (m : Nat) (q : Nat → Int) (hm : 0 < m) :
    Cancellation b M m q ↔ ∃ z, Geometric b M m q z := by
  constructor
  · intro h
    exact ⟨q 0, geometric_of_cancellation hm h⟩
  · rintro ⟨z, h⟩
    exact cancellation_of_geometric hm h

theorem powers_parity {b M z : Int} (h : Cong M (b ^ 2 * z) z) (n : Nat) :
    Cong M (b ^ n * z) (if n % 2 = 0 then z else b * z) := by
  induction n with
  | zero => simpa using Cong.refl M z
  | succ n ih =>
    have hh := ih.mul_left b
    have hp : b * (b ^ n * z) = b ^ (n + 1) * z := by
      rw [Int.pow_succ]
      ac_rfl
    rw [hp] at hh
    by_cases he : n % 2 = 0
    · have hn : (n + 1) % 2 ≠ 0 := by omega
      simpa only [if_pos he, if_neg hn] using hh
    · have hn : (n + 1) % 2 = 0 := by omega
      rw [if_neg he] at hh
      rw [if_pos hn]
      have hp2 : b * (b * z) = b ^ 2 * z := by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
      rw [hp2] at hh
      exact hh.trans h

theorem seed_parity_iff (b M : Int) (m : Nat) (z : Int) :
    Seed b M m z ↔ Cong M ((if m % 2 = 0 then b ^ 2 else b) * z) z := by
  by_cases he : m % 2 = 0
  · rw [if_pos he]
    constructor
    · exact And.left
    · intro h
      exact ⟨h, by simpa only [if_pos he] using powers_parity h m⟩
  · rw [if_neg he]
    constructor
    · intro h
      have hh := powers_parity h.1 m
      rw [if_neg he] at hh
      exact hh.symm.trans h.2
    · intro h
      have h2 : Cong M (b ^ 2 * z) z := by
        have hh := (h.mul_left b).trans h
        simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc] using hh
      have hp : Cong M (b ^ m * z) (b * z) := by
        simpa only [if_neg he] using powers_parity h2 m
      exact ⟨h2, hp.trans h⟩

#print axioms cancellation_iff_geometric
#print axioms cancellation_iff_exists_seed
#print axioms seed_parity_iff

end PaperBulkLinearCharges
