import P196.NeutralNineCap.LocalResetZeroChargeAbsorption

/-! The fourth14 zero-modulo11 family is a finite absorption obstruction,
not an all-time alternating cap trajectory. Every parameter reaches the
same constant state after two steps. This separate endpoint records its
original cap clock at time65, without enumerating minimal failure times
or asserting a physical whole-row lift. -/
namespace NeutralNineCap.LocalResetZeroChargeFailure
open P196.Agent3
open NeutralNineCap.LocalResetZeroChargeAbsorption
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def advance : Nat → Nat×List Nat → Nat×List Nat
  | 0,s => s
  | t+1,s => advance t (Charge.step s.1 s.2)

def at65 : List Nat :=
  [8,8,15,2,9,8,10,14,18,14,10,4,15,9,8,10,9,11,1,9,17,6,7,15,15,11,6,8,1,18,3,14,5,15,10,13,7,16,18,12,2,3,17,12,12,12,16]

/-- The original family has bulk12 but clock0 at time65. An all-time
clock0/1 alternation from the source would require clock1 there. -/
theorem zero_family_clock65 (n : Nat) :
    let S:=advance 65 (6,zeroSource n)
    S=(12,at65) ∧
      (Charge.normalize S.2.reverse (if S.1<9 then 0 else 1)).2=0 := by
  have h:=zero_growing_absorption n
  have hflat : Charge.step 6 (zeroSource n)=(12,zeroMiddle n) := h.2.1
  have hgrow : Charge.step 12 (zeroMiddle n)=(6,zeroFinal) := h.2.2.1
  have hs : advance 65 (6,zeroSource n)=(12,at65) := by
    change advance 63
      (Charge.step (Charge.step 6 (zeroSource n)).1
        (Charge.step 6 (zeroSource n)).2)=(12,at65)
    rw [hflat,hgrow] <;> rfl
  refine ⟨hs,?_⟩
  change (Charge.normalize (advance 65 (6,zeroSource n)).2.reverse
    (if (advance 65 (6,zeroSource n)).1<9 then 0 else 1)).2=0
  rw [hs] <;> rfl

#print axioms zero_family_clock65
end NeutralNineCap.LocalResetZeroChargeFailure
