import P196.V3ProtectedFront.OriginalClockDigits

/-! Composition of bounded kernel-checked digit blocks. -/
namespace V3ProtectedFront.OriginalClockReach
set_option autoImplicit false
set_option Elab.async false

theorem digitRun_add (D : List Nat) (m n : Nat) :
    digitRun D (m+n)=digitRun (digitRun D m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show m+(n+1)=(m+n)+1 by omega,digitRun,ih,digitRun]

#print axioms digitRun_add
end V3ProtectedFront.OriginalClockReach
