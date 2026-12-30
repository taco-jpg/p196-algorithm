import CompactRootSecondLayer
import Lean.PrivateName

/-! One more original spatial column restricts the second-layer words.
No width bound, donor identity or closure of all outer profiles is inferred. -/
namespace Rec0Rotation.CompactRootThirdLayer
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "rootPredecessorCyclicMono" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.cyclic_mono_constant))

private def nextBlock (j : Block) : Block := ⟨(j.val+1)%20,by omega⟩
private def index (j : Block) (r : Fin 4) : Time80 := ⟨4*j.val+r.val,by omega⟩
private def next80 (i : Time80) : Time80 := ⟨(i.val+1)%80,by omega⟩

private theorem phase_index (j : Block) (r : Fin 4) :
    (index j r).val%4=r.val := by dsimp [index]; omega

private theorem profile_index (c d : Block → Bit) (j : Block) (r : Fin 4) :
    secondProfile c d (index j r) =
      match r.val with
      | 0 => ⟨0,1,9⟩
      | 1 => ⟨1,0,0⟩
      | 2 => ⟨(d j).val,1,1+5*(c j).val-(d j).val⟩
      | _ => ⟨1,(c j).val,0⟩ := by
  have hb : (⟨(4*j.val+r.val)/4,by omega⟩ : Block)=j := by
    apply Fin.ext
    change (4*j.val+r.val)/4 = j.val
    omega
  unfold secondProfile
  rw [phase_index]
  change (match r.val with
      | 0 => (⟨0,1,9⟩ : Port)
      | 1 => ⟨1,0,0⟩
      | 2 => ⟨(d ⟨(4*j.val+r.val)/4,by omega⟩).val,1,
          1+5*(c ⟨(4*j.val+r.val)/4,by omega⟩).val-
            (d ⟨(4*j.val+r.val)/4,by omega⟩).val⟩
      | _ => ⟨1,(c ⟨(4*j.val+r.val)/4,by omega⟩).val,0⟩) = _
  rw [hb]

private theorem next_index_zero (j : Block) :
    next80 (index j 0)=index j 1 := by
  apply Fin.ext
  dsimp [next80,index]
  omega

private theorem next_index_one (j : Block) :
    next80 (index j 1)=index j 2 := by
  apply Fin.ext
  dsimp [next80,index]
  omega

private theorem next_index_two (j : Block) :
    next80 (index j 2)=index j 3 := by
  apply Fin.ext
  dsimp [next80,index]
  omega

private theorem next_index_three (j : Block) :
    next80 (index j 3)=index (nextBlock j) 0 := by
  apply Fin.ext
  dsimp [next80,index,nextBlock]
  omega

private theorem phase_step (t : Nat) (p q : Port) (x y : Nat) :
    Step t p x y q ↔ Step (t%4) p x y q := by
  have htwo : (t%4)%2=t%2 := by omega
  simp only [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,Nat.mod_mod,htwo]

private theorem incoming_steps (c d : Block → Bit)
    (p : Time80 → Port) (z : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty z) (liftEighty (secondProfile c d)))
    (i : Time80) :
    Step i.val (p i) (z i) (z (next80 i)) (secondProfile c d i) := by
  have hi : i.val<240 := by have := i.isLt; omega
  have hh := h ⟨i.val,hi⟩
  have hm : i.val%80=i.val := Nat.mod_eq_of_lt i.isLt
  have ht : ((i.val+1)%240)%80=(i.val+1)%80 := by omega
  simpa only [liftEighty,tick,next80,hm,ht] using hh

private theorem at_blocks (c d : Block → Bit)
    (p : Time80 → Port) (z : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty z) (liftEighty (secondProfile c d)))
    (j : Block) :
    Step 0 (p (index j 0)) (z (index j 0)) (z (index j 1)) ⟨0,1,9⟩ ∧
    Step 1 (p (index j 1)) (z (index j 1)) (z (index j 2)) ⟨1,0,0⟩ ∧
    Step 2 (p (index j 2)) (z (index j 2)) (z (index j 3))
      ⟨(d j).val,1,1+5*(c j).val-(d j).val⟩ ∧
    Step 3 (p (index j 3)) (z (index j 3)) (z (index (nextBlock j) 0))
      ⟨1,(c j).val,0⟩ := by
  have hs := incoming_steps c d p z h
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [phase_index,profile_index,next_index_zero] using
      (phase_step _ _ _ _ _).mp (hs (index j 0))
  · simpa only [phase_index,profile_index,next_index_one] using
      (phase_step _ _ _ _ _).mp (hs (index j 1))
  · simpa only [phase_index,profile_index,next_index_two] using
      (phase_step _ _ _ _ _).mp (hs (index j 2))
  · simpa only [phase_index,profile_index,next_index_three] using
      (phase_step _ _ _ _ _).mp (hs (index j 3))

private theorem start_constraints (c d : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat)
    (h0 : Step 0 p0 x0 x1 ⟨0,1,9⟩)
    (h1 : Step 1 p1 x1 x2 ⟨1,0,0⟩)
    (h2 : Step 2 p2 x2 x3 ⟨d.val,1,1+5*c.val-d.val⟩) :
    x2=5*c.val+9*d.val ∧
    (c.val=0 → d.val=0 → x0=0) ∧
    (c.val=0 → d.val=1 → x0=4 ∨ x0=9) ∧
    (c.val=1 → d.val=0 → x0=2) ∧
    (c.val=1 → d.val=1 → x0=7) := by
  rcases p0 with ⟨l0,h0',d0⟩
  rcases p1 with ⟨l1,h1',d1⟩
  rcases p2 with ⟨l2,h2',d2⟩
  have hc := c.isLt
  have hd := d.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h0 h1 h2
  refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem zero_exit (c d : Bit) (p0 p1 p2 p3 : Port)
    (x0 x1 x2 x3 x4 : Nat)
    (hs :
      Step 0 p0 x0 x1 ⟨0,1,9⟩ ∧
      Step 1 p1 x1 x2 ⟨1,0,0⟩ ∧
      Step 2 p2 x2 x3 ⟨d.val,1,1+5*c.val-d.val⟩ ∧
      Step 3 p3 x3 x4 ⟨1,c.val,0⟩) :
    (c.val=0 → x4=0 ∨ x4=1 ∨ x4=9) ∧
    (c.val=0 → d.val=1 → x4=9) := by
  rcases p0 with ⟨l0,h0,d0⟩
  rcases p1 with ⟨l1,h1,d1⟩
  rcases p2 with ⟨l2,h2,d2⟩
  rcases p3 with ⟨l3,h3,d3⟩
  have hc := c.isLt
  have hd := d.isLt
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at hs
  have hc_cases : c.val = 0 ∨ c.val = 1 := by omega
  have hd_cases : d.val = 0 ∨ d.val = 1 := by omega
  have hh_cases : h3 = 0 ∨ h3 = 1 := by omega
  rcases hc_cases with hc0|hc1 <;> rcases hd_cases with hd0|hd1 <;>
    rcases hh_cases with hh0|hh1
  all_goals constructor <;> omega

/-- Any further original period80 column makes c constant. In its zero
branch, d is constant as well. The one branch of c retains an unrestricted
d word here; no stronger persistence conclusion is asserted. -/
theorem third_link_forces_branch_constancy (c d : Block → Bit)
    (p : Time80 → Port) (z : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty z) (liftEighty (secondProfile c d))) :
    ∃ v : Bit, (∀ j, c j=v) ∧ (v=0 → ∃ w : Bit, ∀ j, d j=w) := by
  have hs (j : Block) := at_blocks c d p z h j
  have hb (j : Block) := start_constraints (c j) (d j)
    _ _ _ _ _ _ _ (hs j).1 (hs j).2.1 (hs j).2.2.1
  have he (j : Block) := zero_exit (c j) (d j)
    _ _ _ _ _ _ _ _ _ (hs j)
  have order (j : Block) :
      (c (nextBlock j)).val ≤ (c j).val ∧
      ((c j).val=0 → (d j).val=1 → (d (nextBlock j)).val=1) := by
    have h0 := he j
    have h1 := hb (nextBlock j)
    have hc := (c j).isLt
    have hcn := (c (nextBlock j)).isLt
    have hd := (d j).isLt
    have hdn := (d (nextBlock j)).isLt
    constructor <;> omega
  let a : Block → Bit := fun j => ⟨1-(c j).val,by omega⟩
  have hm (j : Block) : (a j).val ≤ (a (nextBlock j)).val := by
    have h0 := (order j).1
    dsimp [a]
    omega
  have ha : ∀ j, a j=a 0 := by
    exact rootPredecessorCyclicMono a hm
  have hc (j : Block) : c j=c 0 := by
    have hv := congrArg Fin.val (ha j)
    have hj := (c j).isLt
    have hz := (c 0).isLt
    dsimp [a] at hv
    apply Fin.ext
    omega
  refine ⟨c 0,hc,?_⟩
  intro hv
  have hd (j : Block) : (d j).val ≤ (d (nextBlock j)).val := by
    have hz : (c j).val=0 := congrArg Fin.val ((hc j).trans hv)
    have h0 := (order j).2 hz
    have hj := (d j).isLt
    have hn := (d (nextBlock j)).isLt
    omega
  refine ⟨d 0,?_⟩
  exact rootPredecessorCyclicMono d hd

/-- The explicit nonconstant-c two-link family cannot be extended by even
one more original period80 column, for any choice of its d word. -/
theorem isolated_single_block_family (d : Block → Bit)
    (p : Time80 → Port) (z : Time80 → Nat) :
    ¬Link (liftEighty p) (liftEighty z)
      (liftEighty (secondProfile (fun j => if j.val=0 then 1 else 0) d)) := by
  intro h
  obtain ⟨v,hv,_⟩ := third_link_forces_branch_constancy
    (fun j => if j.val=0 then 1 else 0) d p z h
  have h0 := congrArg Fin.val (hv 0)
  have h1 := congrArg Fin.val (hv 1)
  change (1 : Nat)=v.val at h0
  change (0 : Nat)=v.val at h1
  omega

#print axioms third_link_forces_branch_constancy
#print axioms isolated_single_block_family
end Rec0Rotation.CompactRootThirdLayer
