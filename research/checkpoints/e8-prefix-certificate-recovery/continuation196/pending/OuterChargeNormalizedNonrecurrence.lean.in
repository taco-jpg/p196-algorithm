import OuterChargeNormalizedLeftBridge
import NormalizedLeftNonrecurrence

/-!
Whole-state nonrecurrence for the original Charge.step iteration.
The two components are only reordered into the original Left interface.
The normalization carry is unchanged. No coordinate projection or new
clock sequence replaces either complete state or its original carry.
-/
namespace Fusion196.OuterChargeNormalizedNonrecurrence
open P196.Agent3
open Fusion196.PhysicalLanguage
open Fusion196.LiteralNormalizedLeft
open Fusion196.OpposedOuterFusion
open Fusion196.OpposedFusionCharge (left_trace_physical)
open Fusion196.OuterChargeNormalizedLeftBridge
open Fusion196.NormalizedLeftNonrecurrence

set_option autoImplicit false
set_option Elab.async false

def chargeStateAt (q : Left) : Nat → Left
  | 0 => q
  | n+1 =>
    let p := chargeStateAt q n
    ((Charge.step p.2 p.1).2, (Charge.step p.2 p.1).1)

def chargeCarry (q : Left) : Nat :=
  (Charge.normalize q.1.reverse (if q.2 < 9 then 0 else 1)).2

/-- The complete original cap and phase agree at every time. -/
theorem chargeStateAt_eq_leftAt (q : Left)
    (hp : Physical ((leftSample q).word 1))
    (hs : q.2=6 ∨ q.2=12) (n : Nat) :
    chargeStateAt q n = leftAt q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((Charge.step (chargeStateAt q n).2 (chargeStateAt q n).1).2,
      (Charge.step (chargeStateAt q n).2 (chargeStateAt q n).1).1) =
        normLeftUpdate (leftAt q n)
    rw [ih]
    have hphysical := left_trace_physical q hp hs n
    exact charge_step_eq_normalized_left (leftAt q n).1 (leftAt q n).2
      hphysical.1 hphysical.2

private theorem chargeCarry_eq_clock (q : Left)
    (hp : Physical ((leftSample q).word 1))
    (hs : q.2=6 ∨ q.2=12) (n : Nat) :
    chargeCarry (chargeStateAt q n) = clock (leftAt q n) := by
  rw [chargeStateAt_eq_leftAt q hp hs n]
  have hphysical := left_trace_physical q hp hs n
  exact charge_clock_eq_left_clock (leftAt q n).1 (leftAt q n).2 hphysical.2

/-- An eventual alternating carry on the SAME original Charge trace
prevents every repeated complete cap/phase state in that tail. -/
theorem eventually_alternating_charge_states_distinct
    (q : Left) (N r : Nat)
    (hp : Physical ((leftSample q).word 1))
    (hs : q.2=6 ∨ q.2=12)
    (hcarry : ∀ n, N≤n → chargeCarry (chargeStateAt q n)=(n+r)%2)
    (i j : Nat) (hNi : N≤i) (hij : i<j) :
    chargeStateAt q i ≠ chargeStateAt q j := by
  have hclock : ∀ n, N≤n → clock (leftAt q n)=(n+r)%2 := by
    intro n hn
    exact (chargeCarry_eq_clock q hp hs n).symm.trans (hcarry n hn)
  have hdistinct := eventually_alternating_left_states_distinct
    q N r hp hs hclock i j hNi hij
  intro hrepeat
  apply hdistinct
  exact (chargeStateAt_eq_leftAt q hp hs i).symm.trans
    (hrepeat.trans (chargeStateAt_eq_leftAt q hp hs j))

#print axioms chargeStateAt_eq_leftAt
#print axioms eventually_alternating_charge_states_distinct
end Fusion196.OuterChargeNormalizedNonrecurrence
