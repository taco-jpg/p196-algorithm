import P196.Boundaries.Seam152.CarrySeparation.CarrySeparation
namespace N152CarrySeparation
set_option Elab.async false

def exitCarry : List Nat → Nat → Nat
  | [], c => c
  | a::A,c => exitCarry A ((a+c)/10)

def traceExit (T : List Nat) : Nat := T.getLastD 0

theorem traceExit_eq (A : List Nat) (c : Nat) :
    traceExit (trace A c) = exitCarry A c := by
  induction A generalizing c with
  | nil => rfl
  | cons a A ih =>
    simp only [trace, exitCarry, traceExit] at *
    cases A <;> simpa [trace] using ih ((a+c)/10)

#print axioms traceExit_eq
end N152CarrySeparation
