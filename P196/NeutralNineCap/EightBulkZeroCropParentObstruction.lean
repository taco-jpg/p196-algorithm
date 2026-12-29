import P196.NeutralNineCap.EightBulkLiftedCropRecurrence

/-! A uniform all-depth zero-crop obstruction for a complete retained fiber.
Both target-parent inlet rejections are fixed before selecting any of the
nineteen source children. The scalar-nine boundary is included. This does
not discharge parent290's remaining children: its inlet-one target is retained.
The imported ba68/20af sources have their own initial native gate. -/
namespace NeutralNineCap.EightBulkZeroCropParentObstruction

open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkLiftedRawCache
open NeutralNineCap.EightBulkSixZeroCropFamily
open NeutralNineCap.EightBulkTwoColumnGraph

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000

/-- Two fixed rejected target-parent inlets remove every original successor
of all nineteen canonical children. No child-specific scalar bound or
finite source predicate is assumed or evaluated. -/
theorem zero_crop_rejected_parent_fiber {depth k : Nat}
    (D : Domain depth) (F : ExactCache D) (S : SourcePorts D)
    (kept : Fin k → Fin D.count)
    (keepLookup : Fin D.count → Option (Fin k))
    (keepInverse : ∀ j, keepLookup (kept j)=some j)
    (j : Fin k) (Q : List Nat)
    (hQ : Q.length=depth)
    (hraw : F.raw (kept j)=F.known (D.vertex (kept j)).phase++Q)
    (hcrop : F.crop (D.vertex (kept j)).phase=0)
    (hmiss0 : retainedTarget D keepLookup
      ⟨clock ((D.vertex (kept j)).phase.val+1),Q,0⟩=none)
    (hmiss1 : retainedTarget D keepLookup
      ⟨clock ((D.vertex (kept j)).phase.val+1),Q,1⟩=none) :
    ∀ e : Fin 19,
      candidateSuccessors (liftDomain D kept keepLookup keepInverse)
        (liftCache D F S kept keepLookup keepInverse) (joinIndex j e)=[] := by
  intro e
  let a := childScalar D S kept j e
  have ha : a≤18 := by
    dsimp only [a,childScalar,appendedScalar]
    split <;> omega
  have hr : liftedRaw D F S kept (joinIndex j e)=
      F.known (D.vertex (kept j)).phase++(Q++[a]) := by
    simp only [liftedRaw,parent_join,fiber_join,childScalar,a,hraw,
      List.append_assoc]
  have hm (b : Nat) (hb : b≤1) : liftLookup D keepLookup
      ⟨clock ((D.vertex (kept j)).phase.val+1),Q++[a],b⟩=none := by
    have hbit : (a+b)/10=0 ∨ (a+b)/10=1 := by omega
    rcases hbit with h0 | h1
    · exact existingCropLookupNone D keepLookup _ Q a b 0 hQ h0 hmiss0
    · exact existingCropLookupNone D keepLookup _ Q a b 1 hQ h1 hmiss1
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  simp only [candidateSuccessors,liftDomain,liftCache,liftVertex,parent_join]
  rw [hr,hcrop]
  simp only [P196.FinitePrefixSuccessors.successors,
    P196.FinitePrefixSuccessors.cellCandidates,
    List.take_left,List.drop_left,if_pos rfl,ite_true,ite_false,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.filterMap_cons,List.filterMap_nil,
    h0,h1]

#print axioms zero_crop_rejected_parent_fiber
end NeutralNineCap.EightBulkZeroCropParentObstruction
