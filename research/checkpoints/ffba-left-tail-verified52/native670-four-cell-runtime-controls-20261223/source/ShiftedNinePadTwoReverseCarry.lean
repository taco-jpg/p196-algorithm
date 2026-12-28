import P196.N152CarrySeparation.NeutralRunInverse

/-! A reverse-exit obstruction for the full shifted word with low inlet one,
reflected inlet zero, leading pad nine, and terminal pad two plus the true
forward exit.  No target boundedness or physical-trajectory premise is used. -/
namespace UniformCapLeftTailDynamics.ShiftedNinePadTwo
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def ninePadTwo (C : List Nat) : List Nat :=
  List.zipWith (· + ·) (digits C 1 ++ [2 + exitCarry C 1])
    (9 :: (digits C.reverse 0).reverse)

private theorem zero_head_scalar (x c e : Nat)
    (hsource : (x + c) / 10 = 0)
    (htarget : ((x + 1) % 10 + 9 + e) / 10 = 0) :
    x = 9 ∧ c = 0 ∧ e = 0 := by
  have hx : x ≤ 9 := by omega
  by_cases hx9 : x = 9
  · subst x
    have hc : c = 0 := by omega
    have he : e = 0 := by omega
    exact ⟨rfl, hc, he⟩
  · have hx8 : x ≤ 8 := by omega
    have hm : (x + 1) % 10 = x + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at htarget
    omega

/-- The complete residual retains both actual inlets and the true exit pad. -/
theorem nine_pad_two_cons (x : Nat) (C : List Nat) :
    ninePadTwo (x :: C) = ((x + 1) % 10 + 9) ::
      List.zipWith (· + ·)
        (digits C ((x + 1) / 10) ++ [2 + exitCarry C ((x + 1) / 10)])
        (((x + exitCarry C.reverse 0) % 10) ::
          (digits C.reverse 0).reverse) := by
  have hhigh : (digits (x :: C).reverse 0).reverse =
      ((x + exitCarry C.reverse 0) % 10) ::
        (digits C.reverse 0).reverse := by
    rw [List.reverse_cons, digits_append]
    simp only [digits, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append]
  unfold ninePadTwo
  rw [hhigh] <;> rfl

/-- A zero reverse source exit is incompatible with a zero reverse target
exit for this complete padded word, including the empty source. -/
theorem nine_pad_two_reverse_exit_ne_zero (C : List Nat)
    (hC : ∀ x ∈ C, x ≤ 18)
    (hzero : exitCarry C.reverse 0 = 0) :
    exitCarry (ninePadTwo C).reverse 0 ≠ 0 := by
  revert hC hzero
  induction C with
  | nil =>
      intro hC hzero hout
      change (1 : Nat) = 0 at hout
      cases hout
  | cons x C ih =>
      intro hC hzero hout
      have hCtail : ∀ y ∈ C, y ≤ 18 := by
        intro y hy
        exact hC y (by
          simp only [List.mem_cons]
          exact Or.inr hy)
      let T := List.zipWith (· + ·)
        (digits C ((x + 1) / 10) ++ [2 + exitCarry C ((x + 1) / 10)])
        (((x + exitCarry C.reverse 0) % 10) ::
          (digits C.reverse 0).reverse)
      have hword : ninePadTwo (x :: C) = ((x + 1) % 10 + 9) :: T :=
        nine_pad_two_cons x C
      have hsource : (x + exitCarry C.reverse 0) / 10 = 0 := by
        simpa only [List.reverse_cons, exit_append, exitCarry] using hzero
      have htarget :
          ((x + 1) % 10 + 9 + exitCarry T.reverse 0) / 10 = 0 := by
        rw [hword] at hout
        simpa only [List.reverse_cons, exit_append, exitCarry] using hout
      rcases zero_head_scalar x (exitCarry C.reverse 0)
        (exitCarry T.reverse 0) hsource htarget with ⟨hx, hc, he⟩
      have htail : T = ninePadTwo C := by
        dsimp only [T]
        rw [hx, hc] <;> rfl
      rw [htail] at he
      exact ih hCtail hc he

#print axioms nine_pad_two_cons
#print axioms nine_pad_two_reverse_exit_ne_zero
end UniformCapLeftTailDynamics.ShiftedNinePadTwo
