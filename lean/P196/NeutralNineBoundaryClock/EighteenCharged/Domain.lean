import P196.NeutralNineBoundaryClock.NineteenLiteral.Domain
import P196.NeutralNineLeftCharge.Main

/-! Source-only smaller finite obligation for the SAME physical closed
cap theorem. The charge premise below is supplied by the already proved
left20_charge_rows theorem in Actual; no new physical hypothesis is added.
First coefficients0..3 and second coefficient9 reuse earlier certificates.
The original228-edge predicate, guards, crop and phases remain unchanged.
-/
namespace NeutralNineBoundaryClock.EighteenCharged
open Agent2Exterior NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def RemainingAt (t : Nat) : Prop :=
  ∀ a : Fin 15, ∀ b : Fin 19,
    b.val≠9 →
    (((a.val+4 : Nat) : Int)-(b.val : Int))%11=rho t →
    NineteenLiteral.originalFollows 228 t
      ([a.val+4,b.val]++List.replicate 18 9)=false

instance (t : Nat) : Decidable (RemainingAt t) := by
  unfold RemainingAt
  infer_instance

/-- Exact charge of the original two-coefficient/eighteen-nine word. -/
theorem literal_charge (a b : Nat) :
    alternatingSum ([a,b]++List.replicate 18 9)=(a : Int)-(b : Int) := by
  have hz : alternatingSum (List.replicate 18 9)=0 := by decide +kernel
  change (a : Int)-((b : Int)-alternatingSum (List.replicate 18 9))=_
  rw [hz,Int.sub_zero]

#print axioms literal_charge
end NeutralNineBoundaryClock.EighteenCharged
