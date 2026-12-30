import AlternatingRingObstruction

/-!
Complete-state nonrecurrence on one original normalized-left trajectory.
The clock is the original reverse-carry function on that same state.
Reanchoring preserves its phase shift. The return obstruction and the
evenness of a returning stable phase are reused from the original modules.
-/
namespace Fusion196.NormalizedLeftNonrecurrence
open Fusion196.PhysicalLanguage
open Fusion196.LiteralNormalizedLeft
open Fusion196.OpposedOuterFusion
open Fusion196.OpposedFusionCharge (left_trace_physical left_return_even)
open Fusion196.AlternatingRingObstruction (no_left_rotated_alternating)

set_option autoImplicit false
set_option Elab.async false

/-- Structural iteration identity for the original leftAt definition. -/
private theorem reanchor (q : Left) (s n : Nat) :
    leftAt (leftAt q s) n = leftAt q (s+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change normLeftUpdate (leftAt (leftAt q s) n) =
      normLeftUpdate (leftAt q (s+n))
    exact congrArg normLeftUpdate ih

/-- Under an eventual alternating original clock, no two distinct times
in that tail have the same COMPLETE normalized-left cap and stable phase.
No bound on cap length or projected-coordinate return is assumed. -/
theorem eventually_alternating_left_states_distinct
    (q : Left) (N r : Nat)
    (hp : Physical ((leftSample q).word 1))
    (hs : q.2=6 ∨ q.2=12)
    (hclock : ∀ n, N≤n → clock (leftAt q n)=(n+r)%2)
    (i j : Nat) (hNi : N≤i) (hij : i<j) :
    leftAt q i ≠ leftAt q j := by
  intro hrepeat
  let p := leftAt q i
  have hphysical := left_trace_physical q hp hs i
  have hpositive : 0<j-i := by omega
  have hreturn : leftAt p (j-i)=p := by
    change leftAt (leftAt q i) (j-i)=leftAt q i
    rw [reanchor,show i+(j-i)=j by omega]
    exact hrepeat.symm
  have hcondition : LeftCondition p (j-i) :=
    ⟨hpositive,hphysical.1,hphysical.2,hreturn⟩
  have heven := left_return_even p (j-i) hcondition
  have hperiod : j-i=2*((j-i)/2) := by omega
  have hevenCondition : LeftCondition p (2*((j-i)/2)) :=
    hperiod ▸ hcondition
  apply no_left_rotated_alternating p ((j-i)/2) (i+r) hevenCondition
  intro k hk
  change clock (leftAt (leftAt q i) k)=(k+(i+r))%2
  rw [reanchor]
  have hactual := hclock (i+k) (by omega)
  rw [show i+k+r=k+(i+r) by omega] at hactual
  exact hactual

#print axioms eventually_alternating_left_states_distinct
end Fusion196.NormalizedLeftNonrecurrence
