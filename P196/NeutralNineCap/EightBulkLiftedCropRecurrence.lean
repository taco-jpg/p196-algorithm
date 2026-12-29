import P196.NeutralNineCap.EightBulkSixZeroCropFamily

/-! All-depth target-parent recurrences for the original canonical lift.
At crop0 the appended scalar is erased into the parent inlet. At crop1 it
remains in the parent cells, while the free target cell supplies the inlet.
No finite source predicate, rank table, graph, or physical history is evaluated.
The exact source04 supplier remains subject to its independent native gate. -/
namespace NeutralNineCap.EightBulkLiftedCropRecurrence

open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkLiftedRawCache
open NeutralNineCap.EightBulkSixZeroCropFamily
open NeutralNineCap.EightBulkTwoColumnGraph

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000

macro "existingCropEraseSnoc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixZeroCropFamily
    `NeutralNineCap.EightBulkSixZeroCropFamily.erase_snoc))

macro "existingCropLookupNone" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixZeroCropFamily
    `NeutralNineCap.EightBulkSixZeroCropFamily.lift_lookup_none_of_parent))

/-- At zero crop the same appended scalar determines the parent inlet. -/
theorem zero_crop_target_parent {depth : Nat} (t : Fin 304)
    (Q : List Nat) (a b : Nat) (hQ : Q.length=depth) :
    eraseLast depth ⟨t,Q++[a],b⟩=⟨t,Q,(a+b)/10⟩ :=
  existingCropEraseSnoc t Q a b hQ

/-- At one crop the appended scalar remains as the final parent cell. -/
theorem one_crop_target_parent {depth : Nat} (t : Fin 304)
    (Q : List Nat) (a z b : Nat) (hQ : Q.length+1=depth) :
    eraseLast depth ⟨t,(Q++[a])++[z],b⟩=
      ⟨t,Q++[a],(z+b)/10⟩ := by
  have hl : (Q++[a]).length=depth := by
    simpa only [List.length_append,List.length_cons,List.length_nil,
      Nat.add_zero] using hQ
  exact existingCropEraseSnoc t (Q++[a]) z b hl

private theorem filterMap_binary_nil {α β : Type}
    (xs : List α) (f : α×Nat → Option β)
    (hf : ∀ x ∈ xs, f (x,0)=none ∧ f (x,1)=none) :
    (xs.flatMap (fun x => [(x,0),(x,1)])).filterMap f=[] := by
  revert hf
  induction xs with
  | nil =>
      intro hf
      rfl
  | cons x xs ih =>
      intro hf
      have hx := hf x (by simp)
      have ht : ∀ y ∈ xs, f (y,0)=none ∧ f (y,1)=none := by
        intro y hy
        exact hf y (List.mem_cons_of_mem x hy)
      simp only [List.flatMap_cons,List.filterMap_append,List.filterMap_cons,
        List.filterMap_nil,hx.1,hx.2,List.nil_append]
      exact ih ht

/-- Both rejected parent inlets remove all38 original cropped targets,
uniformly in depth and in the source child. The parent cell a stays
explicit; a zero-crop lookup fact cannot be applied to different cells. -/
theorem one_crop_two_parent_rejections_no_successors {depth k : Nat}
    (D : Domain depth) (F : ExactCache D) (S : SourcePorts D)
    (kept : Fin k → Fin D.count)
    (keepLookup : Fin D.count → Option (Fin k))
    (keepInverse : ∀ j, keepLookup (kept j)=some j)
    (j : Fin k) (e : Fin 19) (Q : List Nat)
    (hQ : Q.length+1=depth)
    (hraw : F.raw (kept j)=F.known (D.vertex (kept j)).phase++Q)
    (hcrop : F.crop (D.vertex (kept j)).phase=1)
    (hmiss0 : retainedTarget D keepLookup
      ⟨clock ((D.vertex (kept j)).phase.val+1),
        Q++[childScalar D S kept j e],0⟩=none)
    (hmiss1 : retainedTarget D keepLookup
      ⟨clock ((D.vertex (kept j)).phase.val+1),
        Q++[childScalar D S kept j e],1⟩=none) :
    candidateSuccessors (liftDomain D kept keepLookup keepInverse)
      (liftCache D F S kept keepLookup keepInverse) (joinIndex j e)=[] := by
  let a := childScalar D S kept j e
  have hl : (Q++[a]).length=depth := by
    simpa only [List.length_append,List.length_cons,List.length_nil,
      Nat.add_zero] using hQ
  have hr : liftedRaw D F S kept (joinIndex j e)=
      F.known (D.vertex (kept j)).phase++(Q++[a]) := by
    simp only [liftedRaw,parent_join,fiber_join,childScalar,a,hraw,
      List.append_assoc]
  have hm (z b : Nat) (hz : z<19) (hb : b≤1) :
      liftLookup D keepLookup
        ⟨clock ((D.vertex (kept j)).phase.val+1),(Q++[a])++[z],b⟩=none := by
    have hbit : (z+b)/10=0 ∨ (z+b)/10=1 := by omega
    rcases hbit with h0 | h1
    · exact existingCropLookupNone D keepLookup _ (Q++[a]) z b 0 hl h0 hmiss0
    · exact existingCropLookupNone D keepLookup _ (Q++[a]) z b 1 hl h1 hmiss1
  simp only [candidateSuccessors,liftDomain,liftCache,liftVertex,parent_join]
  rw [hr,hcrop]
  simp only [P196.FinitePrefixSuccessors.successors,
    P196.FinitePrefixSuccessors.cellCandidates,
    List.take_left,List.drop_left,if_pos rfl,ite_true,ite_false,if_neg (by decide : ¬(1=0))]
  apply filterMap_binary_nil
  intro W hW
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hW
  have hz' : z<19 := List.mem_range.mp hz
  exact ⟨hm z 0 hz' (by decide),hm z 1 hz' (by decide)⟩

#print axioms zero_crop_target_parent
#print axioms one_crop_target_parent
#print axioms one_crop_two_parent_rejections_no_successors
end NeutralNineCap.EightBulkLiftedCropRecurrence
