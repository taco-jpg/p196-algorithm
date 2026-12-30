import CompactRootPredecessor

/-! The next outward layer of the branch with innermost column
[18,9,9,8]. These are actual original Step/Link constructions. They do not
identify the outer profile with a donor or assert indefinite extension. -/
namespace Rec0Rotation.CompactRootSecondLayer
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def block (i : Time80) : Block := ⟨i.val/4,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩

def branchOneInner : Time80 → Port :=
  predecessorProfile (fun _ => 1) (fun _ => 0)

def branchOneInnerColumn : Time80 → Nat :=
  predecessorColumn (fun _ => 1)

def secondColumn (c : Block → Bit) (i : Time80) : Nat :=
  match i.val%4 with
  | 0 => 9
  | 1 => 8
  | 2 => 18
  | _ => 9+5*(c (block i)).val

def secondProfile (c d : Block → Bit) (i : Time80) : Port :=
  match i.val%4 with
  | 0 => ⟨0,1,9⟩
  | 1 => ⟨1,0,0⟩
  | 2 => ⟨(d (block i)).val,1,1+5*(c (block i)).val-(d (block i)).val⟩
  | _ => ⟨1,(c (block i)).val,0⟩

private theorem scalar_steps (c d : Bit) :
    Step 0 ⟨0,1,9⟩ 9 8 ⟨0,1,8⟩ ∧
    Step 1 ⟨1,0,0⟩ 8 18 ⟨0,1,0⟩ ∧
    Step 2 ⟨d.val,1,1+5*c.val-d.val⟩ 18 (9+5*c.val) ⟨1,0,8⟩ ∧
    Step 3 ⟨1,c.val,0⟩ (9+5*c.val) 9 ⟨1,0,0⟩ := by
  have hc := c.isLt
  have hd := d.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance]
  omega

/-- Exact four-step equations into the constant branch-one profile.
The fourth target is the actual next block's forced phase-zero value9.
The low carry d remains independent of the phase-three bit c. -/
theorem branch_one_four_steps_iff (p0 p1 p2 p3 : Port) (x0 x1 x2 x3 : Nat) :
    (Step 0 p0 x0 x1 ⟨0,1,8⟩ ∧
      Step 1 p1 x1 x2 ⟨0,1,0⟩ ∧
      Step 2 p2 x2 x3 ⟨1,0,8⟩ ∧
      Step 3 p3 x3 9 ⟨1,0,0⟩) ↔
    ∃ c d : Bit,
      x0=9 ∧ x1=8 ∧ x2=18 ∧ x3=9+5*c.val ∧
      p0=⟨0,1,9⟩ ∧ p1=⟨1,0,0⟩ ∧
      p2=⟨d.val,1,1+5*c.val-d.val⟩ ∧ p3=⟨1,c.val,0⟩ := by
  constructor
  · intro hs
    rcases p0 with ⟨l0,h0,d0⟩
    rcases p1 with ⟨l1,h1,d1⟩
    rcases p2 with ⟨l2,h2,d2⟩
    rcases p3 with ⟨l3,h3,d3⟩
    simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
    have hc : x3=9 ∨ x3=14 := by omega
    rcases hc with hc|hc
    · refine ⟨0,⟨l2,by omega⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first | omega | (congr 1 <;> (try dsimp) <;> omega)
    · refine ⟨1,⟨l2,by omega⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
      all_goals first | omega | (congr 1 <;> (try dsimp) <;> omega)
  · rintro ⟨c,d,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact scalar_steps c d

private theorem phase_step (t : Nat) (p q : Port) (x y : Nat) :
    Step t p x y q ↔ Step (t%4) p x y q := by
  have htwo : (t%4)%2=t%2 := by omega
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Nat.mod_mod,htwo]

private theorem block_next (i : Time80) (h : i.val%4<3) :
    block (next80 i)=block i := by
  apply Fin.ext
  dsimp [block,next80]
  have := i.isLt
  omega

private theorem all_steps (c d : Block → Bit) :
    ∀ i, Step i.val (secondProfile c d i) (secondColumn c i)
      (secondColumn c (next80 i)) (branchOneInner i) := by
  intro i
  have hs := scalar_steps (c (block i)) (d (block i))
  have hc : i.val%4=0 ∨ i.val%4=1 ∨ i.val%4=2 ∨ i.val%4=3 := by omega
  apply (phase_step _ _ _ _ _).mpr
  rcases hc with hc|hc|hc|hc
  · have hn : (next80 i).val%4=1 := by dsimp [next80]; omega
    simpa only [secondProfile,secondColumn,branchOneInner,predecessorProfile,hc,hn]
      using hs.1
  · have hn : (next80 i).val%4=2 := by dsimp [next80]; omega
    simpa only [secondProfile,secondColumn,branchOneInner,predecessorProfile,hc,hn]
      using hs.2.1
  · have hn : (next80 i).val%4=3 := by dsimp [next80]; omega
    have hb := block_next i (by omega)
    simpa only [secondProfile,secondColumn,branchOneInner,predecessorProfile,hc,hn,hb]
      using hs.2.2.1
  · have hn : (next80 i).val%4=0 := by dsimp [next80]; omega
    simpa only [secondProfile,secondColumn,branchOneInner,predecessorProfile,hc,hn]
      using hs.2.2.2

private theorem outer_link (c d : Block → Bit) :
    Link (liftEighty (secondProfile c d)) (liftEighty (secondColumn c))
      (liftEighty branchOneInner) := by
  intro i
  let j : Time80 := ⟨i.val%80,by omega⟩
  have h := all_steps c d j
  have h4 : (i.val%80)%4=i.val%4 := by omega
  have h2 : (i.val%80)%2=i.val%2 := by omega
  have ht : ((i.val+1)%240)%80=(i.val%80+1)%80 := by omega
  simpa only [j,liftEighty,tick,next80,Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,h4,h2,ht]
    using h

/-- Two complete original Links for arbitrary twenty-block binary words.
This is a constructive two-column path with its exact outer profile, including
the temporal seam. The existing inverse reconstructs this same outer column. -/
theorem branch_one_two_links (c d : Block → Bit) :
    Link (liftEighty (secondProfile c d)) (liftEighty (secondColumn c))
      (liftEighty branchOneInner) ∧
    Link (liftEighty branchOneInner) (liftEighty branchOneInnerColumn)
      (fun i => rootPort i.val) ∧
    rebuild (liftEighty (secondProfile c d)) (liftEighty branchOneInner) =
      liftEighty (secondColumn c) := by
  have h := outer_link c d
  have hi : Link (liftEighty branchOneInner) (liftEighty branchOneInnerColumn)
      (fun i => rootPort i.val) :=
    (root_predecessor_eighty_construct (fun _ => 1) (fun _ => 0)).1
  exact ⟨h,hi,rebuild_eq _ _ _ h⟩

/-- Local two-column compatibility does not itself force the outer profile
to have period four. This witness is not a donor profile or an indefinitely
extendible outer boundary. -/
theorem nonconstant_outer_two_link_witness :
    ∃ p : Time80 → Port, ∃ y : Time80 → Nat,
      Link (liftEighty p) (liftEighty y) (liftEighty branchOneInner) ∧
      Link (liftEighty branchOneInner) (liftEighty branchOneInnerColumn)
        (fun i => rootPort i.val) ∧
      p 2 ≠ p 6 ∧ y 3 ≠ y 7 := by
  let c : Block → Bit := fun j => if j.val=0 then 1 else 0
  let d : Block → Bit := fun _ => 0
  let p := secondProfile c d
  let y := secondColumn c
  have h := branch_one_two_links c d
  refine ⟨p,y,h.1,h.2.1,?_,?_⟩
  · intro he
    have hh := congrArg Port.delay he
    change (6 : Nat)=1 at hh
    omega
  · intro he
    change (14 : Nat)=9 at he
    omega

#print axioms branch_one_four_steps_iff
#print axioms branch_one_two_links
#print axioms nonconstant_outer_two_link_witness
end Rec0Rotation.CompactRootSecondLayer
