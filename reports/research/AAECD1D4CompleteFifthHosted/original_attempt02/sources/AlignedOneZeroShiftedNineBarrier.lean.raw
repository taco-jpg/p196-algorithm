import P196.N152CarrySeparation.NeutralEvenBarrier

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
A complete aligned step with low inlet one and high inlet zero cannot
have reverse exit zero at inlet one and then a shifted-nine step with
low inlet zero and reverse exit zero at inlet zero, when the original
word has reverse exit zero at inlet zero. The empty original word is
included. No coefficient bound, border bound or width premise is used.
The copied reverse-exit support and accepted aligned/window identities
receive zero repeated mathematical credit.
-/
namespace N76AlignedOneZeroShiftedNineBarrier
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.NeutralEvenBarrier
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

/-- A complete aligned step and the following shifted-nine step cannot
retain these three zero reverse exits. -/
theorem aligned_one_zero_shifted_nine_zero_impossible
    (A : List Nat) (L : Nat)
    (hA : exitCarry A.reverse 0=0)
    (hB : exitCarry (aligned A 1 0).reverse 1=0)
    (hW : exitCarry (window (aligned A 1 0) 0 1 [L] [9] []).reverse 0=0) :
    False := by
  cases A with
  | nil =>
      change (1 : Nat)=0 at hB
      omega
  | cons a T =>
      let b := (a+1)%10+(a+exitCarry T.reverse 0)%10
      let B := aligned T ((a+1)/10) 0
      have step : aligned (a::T) 1 0=b::B := aligned_cons a T 1 0
      rw [reverse_exit] at hA
      have a_small : a+exitCarry T.reverse 0<10 := by omega
      have a_mod : (a+exitCarry T.reverse 0)%10=a+exitCarry T.reverse 0 :=
        Nat.mod_eq_of_lt a_small
      rw [step,reverse_exit] at hB
      have b_small : b<10 := by omega
      have b_mod : b%10=b := Nat.mod_eq_of_lt b_small
      rw [step,window_cons,reverse_exit] at hW
      simp only [Nat.add_zero,b_mod] at hW
      have b_zero : b=0 := by omega
      have b_value : b=(a+1)%10+(a+exitCarry T.reverse 0)%10 := rfl
      rw [a_mod] at b_value
      have a_zero : a=0 := by omega
      have a_one : (a+1)%10=1 := by
        simpa only [a_zero] using (show (0+1)%10=1 from rfl)
      rw [a_one] at b_value
      omega

#print axioms aligned_one_zero_shifted_nine_zero_impossible
end N76AlignedOneZeroShiftedNineBarrier
