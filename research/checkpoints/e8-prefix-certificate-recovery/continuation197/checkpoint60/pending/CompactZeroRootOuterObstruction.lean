import CompactVariableRootExtraLink
import Lean.PrivateName

/-! The zero-root branch stops at its next outward column.
The two incoming Links below retain the original profiles, columns, and
cyclic lift. A contradiction already occurs in three consecutive phases;
no donor, width census, or solver result is used. -/
namespace Rec0Rotation.CompactZeroRootOuterObstruction
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactVariableRoot
open Rec0Rotation.CompactVariableRootExtraLink
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

macro "zeroRootOriginalBlockConstraints" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactVariableRootExtraLink
    `Rec0Rotation.CompactVariableRootExtraLink.block_constraints))

private theorem first_three_impossible
    (l d : Nat) (hl : l≤1) (hd : d≤1)
    (p0 p1 p2 : Port) (z0 z1 z2 z3 : Nat)
    (h0 : Step 0 p0 z0 z1 ⟨l,0,1+l⟩)
    (h1 : Step 1 p1 z1 z2 ⟨1,0,0⟩)
    (h2 : Step 2 p2 z2 z3 ⟨d,1,9-d⟩) : False := by
  rcases p0 with ⟨l0,h0',d0⟩
  rcases p1 with ⟨l1,h1',d1⟩
  rcases p2 with ⟨l2,h2',d2⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h0 h1 h2
  have hz1 : 9≤z1 ∧ z1≤11 := by omega
  have hz2 : z2≤3 ∨ z2=9 := by omega
  have hdc : d=0 ∨ d=1 := by omega
  rcases hdc with hdc|hdc
  all_goals
    subst d
    omega

private theorem zero_block_ports
    (q0 q1 q2 q3 : Port) (x1 x2 x3 : Nat)
    (h0 : Step 0 q0 1 x1 ⟨0,0,4⟩)
    (h1 : Step 1 q1 x1 x2 ⟨0,0,0⟩)
    (h2 : Step 2 q2 x2 x3 ⟨1,0,1⟩)
    (h3 : Step 3 q3 x3 1 ⟨1,0,0⟩) :
    q0.lo≤1 ∧ q2.lo≤1 ∧
    q0=⟨q0.lo,0,1+q0.lo⟩ ∧
    q1=⟨1,0,0⟩ ∧ q2=⟨q2.lo,1,9-q2.lo⟩ := by
  rcases q0 with ⟨l0,h0',d0⟩
  rcases q1 with ⟨l1,h1',d1⟩
  rcases q2 with ⟨l2,h2',d2⟩
  rcases q3 with ⟨l3,h3',d3⟩
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h0 h1 h2 h3
  have hx1 : x1=5 := by omega
  subst x1
  have hx2 : x2=11 := by omega
  subst x2
  have hx3 : x3=10 := by omega
  subst x3
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first | omega | (congr 1 <;> omega)

/-- No two original incoming columns can lie outside the canonical zero-root
predecessor profile. Both Links use exactly the same intermediate q and x;
the block-start values are obtained from that incoming Link itself. -/
theorem zero_predecessor_no_two_incoming_links
    (p q : Time80 → Port) (y x : Time80 → Nat)
    (hin : Link (liftEighty q) (liftEighty x)
      (liftEighty (outerProfile (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0)))) :
    ¬ Link (liftEighty p) (liftEighty y) (liftEighty q) := by
  intro hout
  have hx0 := (zeroRootOriginalBlockConstraints
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    q x hin (0 : Block)).2.1 rfl rfl
  have hx4 := (zeroRootOriginalBlockConstraints
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    q x hin (1 : Block)).2.1 rfl rfl
  change x (0 : Time80)=1 at hx0
  change x (4 : Time80)=1 at hx4
  have h0 := hin (0 : Time)
  have h1 := hin (1 : Time)
  have h2 := hin (2 : Time)
  have h3 := hin (3 : Time)
  change Step 0 (q 0) (x 0) (x 1) ⟨0,0,4⟩ at h0
  change Step 1 (q 1) (x 1) (x 2) ⟨0,0,0⟩ at h1
  change Step 2 (q 2) (x 2) (x 3) ⟨1,0,1⟩ at h2
  change Step 3 (q 3) (x 3) (x 4) ⟨1,0,0⟩ at h3
  rw [hx0] at h0
  rw [hx4] at h3
  have hp := zero_block_ports (q 0) (q 1) (q 2) (q 3)
    (x 1) (x 2) (x 3) h0 h1 h2 h3
  have g0 := hout (0 : Time)
  have g1 := hout (1 : Time)
  have g2 := hout (2 : Time)
  change Step 0 (p 0) (y 0) (y 1) (q 0) at g0
  change Step 1 (p 1) (y 1) (y 2) (q 1) at g1
  change Step 2 (p 2) (y 2) (y 3) (q 2) at g2
  rw [hp.2.2.1] at g0
  rw [hp.2.2.2.1] at g1
  rw [hp.2.2.2.2] at g2
  exact first_three_impossible (q 0).lo (q 2).lo hp.1 hp.2.1
    (p 0) (p 1) (p 2) (y 0) (y 1) (y 2) (y 3) g0 g1 g2

/-- In particular, every member of the constructed two-word zero-root outer
family has no further original incoming Link. -/
theorem zero_extra_no_incoming_link (l d : Block → Bit)
    (p : Time80 → Port) (y : Time80 → Nat) :
    ¬ Link (liftEighty p) (liftEighty y)
      (liftEighty (zeroExtraProfile l d)) :=
  zero_predecessor_no_two_incoming_links p (zeroExtraProfile l d)
    y zeroExtraColumn (zero_root_two_links l d).1

#print axioms zero_predecessor_no_two_incoming_links
#print axioms zero_extra_no_incoming_link
end Rec0Rotation.CompactZeroRootOuterObstruction
