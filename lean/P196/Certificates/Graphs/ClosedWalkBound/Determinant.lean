import P196.Certificates.Graphs.ClosedWalkBound.Rows

/-! Integer Laplace determinants and the exact expansion bound needed
in REPORT_201 Theorem 201.4. This module is internal proof infrastructure;
the closed-walk shortening theorem requires the later existence bridge. -/

namespace PaperClosedWalkBound

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

abbrev determinant (A : Nat → Nat → Int) := det A

theorem contract_absolute_bound {α : Type} (f : α → Int) (z : List α → Int)
    (xs : List α) (M : Nat)
    (h : ∀ pre a post, xs=pre++a::post → (f a*z (pre++post)).natAbs≤M) :
    (contract f z xs).natAbs≤xs.length*M := by
  induction xs generalizing z with
  | nil => simp only [contract,Int.natAbs_zero,List.length_nil,Nat.zero_mul,Nat.le_refl]
  | cons a as ih =>
    have hh := h [] a as rfl
    simp only [List.nil_append] at hh
    have ht := ih (fun bs => z (a::bs)) (by
      intro pre b post he
      have hl := h (a::pre) b post (by simp only [List.cons_append,he])
      simpa only [List.cons_append] using hl)
    have ha := Int.natAbs_sub_le (f a*z as) (contract f (fun bs => z (a::bs)) as)
    simp only [contract,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem determinant_expansion_bound (A : Nat → Nat → Int) (is js : List Nat)
    (M : Nat) (hlen : is.length=js.length)
    (hb : ∀ i, i∈is → ∀ j, j∈js → (A i j).natAbs ≤ M) :
    (determinant A is js).natAbs ≤ factorial is.length * M^is.length := by
  induction is generalizing js with
  | nil =>
    have hj : js=[] := List.length_eq_zero_iff.mp hlen.symm
    subst js
    simp [determinant,det,factorial]
  | cons i is ih =>
    have hs : js.length=is.length+1 := by simpa only [List.length_cons] using hlen.symm
    have ht (pre : List Nat) (j : Nat) (post : List Nat) (heq : js=pre++j::post) :
        (A i j*determinant A is (pre++post)).natAbs ≤
          M*(factorial is.length*M^is.length) := by
      have he : (pre++post).length=is.length := by
        rw [heq,List.length_append,List.length_cons] at hs
        simp only [List.length_append]
        omega
      have hd := ih (pre++post) he.symm (by
        intro r hr c hc
        apply hb r (by simp [hr]) c
        rw [heq]
        simp only [List.mem_append,List.mem_cons] at hc ⊢
        exact hc.elim Or.inl (fun hh => Or.inr (Or.inr hh)))
      have ha := hb i (by simp) j (by rw [heq]; simp)
      simp only [Int.natAbs_mul]
      exact Nat.mul_le_mul ha hd
    have hsum := contract_absolute_bound (A i) (determinant A is) js
      (M*(factorial is.length*M^is.length)) ht
    change (contract (A i) (determinant A is) js).natAbs ≤ _
    apply Nat.le_trans hsum
    rw [hs]
    simp only [List.length_cons, factorial, Nat.pow_succ]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem factorial_le_power (n : Nat) : factorial n ≤ n^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hp := Nat.pow_le_pow_left (Nat.le_succ n) n
    have hh := Nat.mul_le_mul_left (n+1) (Nat.le_trans ih hp)
    change (n+1)*factorial n ≤ (n+1)^(n+1)
    rw [Nat.pow_succ, Nat.mul_comm ((n+1)^n) (n+1)]
    exact hh

theorem determinant_power_bound (A : Nat → Nat → Int) (is js : List Nat)
    (M : Nat) (hlen : is.length=js.length)
    (hb : ∀ i, i∈is → ∀ j, j∈js → (A i j).natAbs ≤ M) :
    (determinant A is js).natAbs ≤ (is.length*M)^is.length := by
  have hd := determinant_expansion_bound A is js M hlen hb
  have hf := Nat.mul_le_mul_right (M^is.length) (factorial_le_power is.length)
  rw [←Nat.mul_pow] at hf
  exact Nat.le_trans hd hf

def walkBound (E D : Nat) : Nat := ((E+1)*max 1 D)^(E+1)

theorem determinant_source_bound (A : Nat → Nat → Int) (is js : List Nat)
    (E D : Nat) (hlen : is.length=js.length) (hsize : is.length≤E+1)
    (hb : ∀ i, i∈is → ∀ j, j∈js → (A i j).natAbs ≤ max 1 D) :
    (determinant A is js).natAbs ≤ walkBound E D := by
  have hd := determinant_power_bound A is js (max 1 D) hlen hb
  have hbases : is.length*max 1 D ≤ (E+1)*max 1 D := Nat.mul_le_mul_right _ hsize
  have hp := Nat.pow_le_pow_left hbases is.length
  have hpos : 0<(E+1)*max 1 D := Nat.mul_pos (by omega) (by omega)
  exact Nat.le_trans hd (Nat.le_trans hp (Nat.pow_le_pow_right hpos hsize))

end PaperClosedWalkBound
