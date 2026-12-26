import P196.UniformCapLeftTailDynamics.ShiftedZeroPrefix

/-! Thin carry lifts of the accepted shifted-prefix obstruction.
Both proofs reuse source_one_target_zero without a new induction. -/
namespace UniformCapLeftTailDynamics.ShiftedZeroPrefix
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A leading pad at most eight permits either target inlet. -/
theorem source_one_target_bit (P : List Nat) (p c : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hone : exitCarry P 0 = 1)
    (hB : ∀ x ∈ word P p, x ≤ 18)
    (hp : p ≤ 8) (hc : c ≤ 1) :
    exitCarry (word P p) c = 0 := by
  by_cases hc0 : c = 0
  · subst c
    exact source_one_target_zero P p hP hone hB
  · have hc1 : c = 1 := by omega
    subst c
    cases P with
    | nil =>
      simp [exitCarry] at hone
    | cons x R =>
      let T := List.zipWith (· + ·) (digits R (x / 10) ++ [0])
        (digits (x :: R).reverse 0).reverse
      have hw : word (x :: R) p = (x % 10 + p) :: T := by rfl
      have hbump : word (x :: R) (p + 1) =
          (x % 10 + (p + 1)) :: T := by rfl
      have hBump : ∀ y ∈ word (x :: R) (p + 1), y ≤ 18 := by
        intro y hy
        rw [hbump] at hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · have hm : x % 10 < 10 := Nat.mod_lt x (by decide)
          omega
        · exact hB y (by
            rw [hw]
            simp only [List.mem_cons]
            exact Or.inr hy)
      have hout := source_one_target_zero (x :: R) (p + 1) hP hone hBump
      rw [hbump] at hout
      rw [hw]
      change exitCarry T ((x % 10 + p + 1) / 10) = 0
      change exitCarry T ((x % 10 + (p + 1)) / 10) = 0 at hout
      simpa only [Nat.add_assoc] using hout

def wordOne (P : List Nat) (p : Nat) : List Nat :=
  List.zipWith (· + ·) (digits P 1 ++ [0])
    (p :: (digits P.reverse 0).reverse)

/-- Prepending thirteen lifts the low inlet and target inlet to one.
The physical leading pad retains the actual reverse carry. -/
theorem one_inlet_source_one_target_zero (P : List Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hone : exitCarry P 1 = 1)
    (hB : ∀ x ∈ wordOne P (3 + exitCarry P.reverse 0), x ≤ 18) :
    exitCarry (wordOne P (3 + exitCarry P.reverse 0)) 1 = 0 := by
  let c := exitCarry P.reverse 0
  have hrev : ∀ x ∈ P.reverse, x ≤ 18 := by
    simpa only [List.mem_reverse] using hP
  have hc : c ≤ 1 := exit_bound P.reverse 0 (by decide) hrev
  have hm : (13 + c) % 10 = 3 + c := by omega
  have hd : digits (13 :: P).reverse 0 =
      digits P.reverse 0 ++ [3 + c] := by
    rw [List.reverse_cons, digits_append]
    change digits P.reverse 0 ++ [(13 + c) % 10] =
      digits P.reverse 0 ++ [3 + c]
    rw [hm]
  have hh : (digits (13 :: P).reverse 0).reverse =
      (3 + c) :: (digits P.reverse 0).reverse := by
    rw [hd]
    simp
  have hw : word (13 :: P) 7 = 10 :: wordOne P (3 + c) := by
    unfold word wordOne
    rw [hh]
    rfl
  have hsource : exitCarry (13 :: P) 0 = 1 := by
    change exitCarry P 1 = 1
    exact hone
  have hsourceB : ∀ x ∈ (13 :: P), x ≤ 18 := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hP x hx
  have htargetB : ∀ x ∈ word (13 :: P) 7, x ≤ 18 := by
    intro x hx
    rw [hw] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · decide
    · exact hB x hx
  have hout := source_one_target_zero (13 :: P) 7 hsourceB hsource htargetB
  rw [hw] at hout
  change exitCarry (wordOne P (3 + c)) 1 = 0 at hout
  exact hout

#print axioms source_one_target_bit
#print axioms one_inlet_source_one_target_zero
end UniformCapLeftTailDynamics.ShiftedZeroPrefix
