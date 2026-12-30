import P196.NeutralNineCap.EightBulkLiftedCropRecurrence

/-! Positive retained-target transport for the original canonical lift.
The exact output fiber is recovered symbolically from the appended scalar
and the same target bit. A rejected inlet-zero target plus a retained
inlet-one target gives a uniform local fiber decrease at every depth when
the original source ports are low0/last1/bit0 at even phase parity.

This is a local transition result, not an all-history rank certificate.
No successor predicate, raw rank, direction table, or child census is
evaluated. The already selected ba68/20af sources are unchanged. -/
namespace NeutralNineCap.EightBulkRetainedFiberTransfer

open P196.FiniteRankCertificate
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkLiftedRawCache
open NeutralNineCap.EightBulkSixZeroCropFamily
open NeutralNineCap.EightBulkLiftedCropRecurrence
open NeutralNineCap.EightBulkDepthChainProduction
open NeutralNineCap.EightBulkTwoColumnGraph

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000

macro "existingResidualParentVertex" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixZeroCropFamily
    `NeutralNineCap.EightBulkSixZeroCropFamily.parent290_vertex))

macro "existingResidualParentRaw" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixZeroCropFamily
    `NeutralNineCap.EightBulkSixZeroCropFamily.parent290_raw))

macro "existingResidualParentPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixZeroCropFamily
    `NeutralNineCap.EightBulkSixZeroCropFamily.parent290_ports))

macro "existingResidualTargetMissing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixZeroCropFamily
    `NeutralNineCap.EightBulkSixZeroCropFamily.target8011_missing))

/-- Positive counterpart of the rejected-parent lookup. Exact decoded
parent equality is retained, rather than inferred from a possibly
overapproximating Domain.lookup result. -/
theorem retained_target_fiber {depth k : Nat}
    (D : Domain depth) (kept : Fin k → Fin D.count)
    (keepLookup : Fin D.count → Option (Fin k))
    (keepInverse : ∀ j, keepLookup (kept j)=some j)
    (j : Fin k) (t : Fin 304) (Q : List Nat) (a b : Nat)
    (hQ : Q.length=depth) (ha : a≤18) (hb : b≤1)
    (hparent : D.vertex (kept j)=⟨t,Q,(a+b)/10⟩) :
    ∃ f : Fin 19, f.val=2*a+b-19*((a+b)/10) ∧
      liftLookup D keepLookup ⟨t,Q++[a],b⟩=
        some (joinIndex j f) := by
  have he : 2*a+b-19*((a+b)/10)<19 := by omega
  refine ⟨⟨2*a+b-19*((a+b)/10),he⟩,rfl,?_⟩
  have hg : (Q++[a]).getD depth 0=a := by
    rw [←hQ]
    exact existingFamilyAppendGetD Q a
  have hbit : (D.vertex (kept j)).bit=(a+b)/10 := by
    rw [hparent]
  unfold liftLookup
  rw [zero_crop_target_parent t Q a b hQ,←hparent,D.inverse]
  dsimp only
  rw [keepInverse]
  simp only [hg,hbit,dif_pos he]

private theorem shift_one_scalar {depth k : Nat}
    (D : Domain depth) (S : SourcePorts D)
    (kept : Fin k → Fin D.count) (j : Fin k) (e : Fin 19)
    (hbit : (D.vertex (kept j)).bit=0)
    (hlow : S.lowExit (kept j)=0)
    (hlast : S.lastCoefficient (kept j)=1)
    (hparity : EightBulkRotation.phase (D.vertex (kept j)).phase.val%2=0) :
    childScalar D S kept j e=e.val/2+1 := by
  have he := e.isLt
  have hb : bitFin D (kept j)=⟨0,by decide⟩ := by
    apply Fin.ext
    exact hbit
  unfold childScalar
  rw [hb,hlow,hlast]
  simp only [appendedScalar,hbit,hparity]
  dsimp [fiberCell,fiberBit]
  simp only [Nat.zero_add,Nat.add_zero]
  omega

private theorem zero_crop_successor_lookup {depth k : Nat}
    (D : Domain depth) (F : ExactCache D) (S : SourcePorts D)
    (kept : Fin k → Fin D.count)
    (keepLookup : Fin D.count → Option (Fin k))
    (keepInverse : ∀ j, keepLookup (kept j)=some j)
    (j : Fin k) (e : Fin 19) (Q : List Nat)
    (hraw : F.raw (kept j)=F.known (D.vertex (kept j)).phase++Q)
    (hcrop : F.crop (D.vertex (kept j)).phase=0)
    (u : Fin (19*k))
    (hu : u∈candidateSuccessors
      (liftDomain D kept keepLookup keepInverse)
      (liftCache D F S kept keepLookup keepInverse) (joinIndex j e)) :
    ∃ b : Nat, b≤1 ∧
      liftLookup D keepLookup
        ⟨clock ((D.vertex (kept j)).phase.val+1),
          Q++[childScalar D S kept j e],b⟩=some u := by
  let a := childScalar D S kept j e
  have hr : liftedRaw D F S kept (joinIndex j e)=
      F.known (D.vertex (kept j)).phase++(Q++[a]) := by
    simp only [liftedRaw,parent_join,fiber_join,childScalar,a,hraw,
      List.append_assoc]
  have hs : u∈([(Q++[a],0),(Q++[a],1)] :
      List (List Nat×Nat)).filterMap
        (fun q => liftLookup D keepLookup
          ⟨clock ((D.vertex (kept j)).phase.val+1),q.1,q.2⟩) := by
    simpa only [candidateSuccessors,liftDomain,liftCache,liftVertex,
      parent_join,hr,hcrop,P196.FinitePrefixSuccessors.successors,
      P196.FinitePrefixSuccessors.cellCandidates,List.take_left,
      List.drop_left,if_pos rfl,ite_true,ite_false,List.flatMap_cons,List.flatMap_nil,
      List.append_nil] using hu
  obtain ⟨q,hq,hlookup⟩ := List.mem_filterMap.mp hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨0,by decide,hlookup⟩
  · exact ⟨1,by decide,hlookup⟩

/-- A uniform local contraction on the original nineteen-child fiber.
The retained target parent changes from j to jnext, so this conclusion
does not silently assert monotonicity of the full candidate index or
of an arbitrary subsequent transition. -/
theorem zero_crop_shift_one_survivors_contract {depth k : Nat}
    (D : Domain depth) (F : ExactCache D) (S : SourcePorts D)
    (kept : Fin k → Fin D.count)
    (keepLookup : Fin D.count → Option (Fin k))
    (keepInverse : ∀ j, keepLookup (kept j)=some j)
    (j jnext : Fin k) (Q : List Nat)
    (hQ : Q.length=depth)
    (hraw : F.raw (kept j)=F.known (D.vertex (kept j)).phase++Q)
    (hcrop : F.crop (D.vertex (kept j)).phase=0)
    (hbit : (D.vertex (kept j)).bit=0)
    (hlow : S.lowExit (kept j)=0)
    (hlast : S.lastCoefficient (kept j)=1)
    (hparity : EightBulkRotation.phase (D.vertex (kept j)).phase.val%2=0)
    (hmiss0 : retainedTarget D keepLookup
      ⟨clock ((D.vertex (kept j)).phase.val+1),Q,0⟩=none)
    (htarget : D.vertex (kept jnext)=
      ⟨clock ((D.vertex (kept j)).phase.val+1),Q,1⟩) :
    ∀ (e : Fin 19) (u : Fin (19*k)),
      u∈candidateSuccessors (liftDomain D kept keepLookup keepInverse)
        (liftCache D F S kept keepLookup keepInverse) (joinIndex j e) →
      16≤e.val ∧ parentIndex u=jnext ∧
        (fiberIndex u).val≤2 ∧ (fiberIndex u).val<e.val := by
  intro e u hu
  let a := childScalar D S kept j e
  have haFormula : a=e.val/2+1 :=
    shift_one_scalar D S kept j e hbit hlow hlast hparity
  have he := e.isLt
  have ha : a≤10 := by omega
  obtain ⟨b,hb,hlookup⟩ := zero_crop_successor_lookup
    D F S kept keepLookup keepInverse j e Q hraw hcrop u hu
  have hq : (a+b)/10=0 ∨ (a+b)/10=1 := by omega
  rcases hq with hzero | hone
  · have hnone := existingCropLookupNone D keepLookup
      (clock ((D.vertex (kept j)).phase.val+1)) Q a b 0 hQ hzero hmiss0
    rw [hnone] at hlookup
    cases hlookup
  · have hp : D.vertex (kept jnext)=
        ⟨clock ((D.vertex (kept j)).phase.val+1),Q,(a+b)/10⟩ := by
      rw [hone]
      exact htarget
    obtain ⟨f,hf,hflookup⟩ := retained_target_fiber
      D kept keepLookup keepInverse jnext _ Q a b hQ (by omega) hb hp
    have hu' : u=joinIndex jnext f :=
      Option.some.inj (hlookup.symm.trans hflookup)
    have hfval : f.val=2*a+b-19 := by
      simpa only [hone,Nat.mul_one] using hf
    have hlarge : 16≤e.val := by omega
    have hsmall : f.val≤2 := by omega
    subst u
    refine ⟨hlarge,parent_join jnext f,?_,?_⟩
    · simpa only [fiber_join] using hsmall
    · rw [fiber_join]
      omega

/-- A surviving parent at crop1 contributes its complete canonical
nineteen-fiber to the original successor list. The free final target cell
is not an independently imposed inlet: carry_fiber_sound fixes both. -/
theorem one_crop_retained_fiber_complete {depth k : Nat}
    (D : Domain depth) (F : ExactCache D) (S : SourcePorts D)
    (kept : Fin k → Fin D.count)
    (keepLookup : Fin D.count → Option (Fin k))
    (keepInverse : ∀ j, keepLookup (kept j)=some j)
    (j jnext : Fin k) (e : Fin 19) (Q : List Nat)
    (hraw : F.raw (kept j)=F.known (D.vertex (kept j)).phase++Q)
    (hcrop : F.crop (D.vertex (kept j)).phase=1)
    (c : Nat)
    (htarget : D.vertex (kept jnext)=
      ⟨clock ((D.vertex (kept j)).phase.val+1),
        Q++[childScalar D S kept j e],c⟩) :
    ∀ f : Fin 19, joinIndex jnext f∈candidateSuccessors
      (liftDomain D kept keepLookup keepInverse)
      (liftCache D F S kept keepLookup keepInverse) (joinIndex j e) := by
  intro f
  let a := childScalar D S kept j e
  let bit := bitFin D (kept jnext)
  let z := fiberCell bit f
  let d := fiberBit bit f
  have hz : z≤18 := (carry_fiber_sound bit f).1
  have hd : d≤1 := (carry_fiber_sound bit f).2.1
  have hr : liftedRaw D F S kept (joinIndex j e)=
      F.known (D.vertex (kept j)).phase++(Q++[a]) := by
    simp only [liftedRaw,parent_join,fiber_join,childScalar,a,hraw,
      List.append_assoc]
  have hcells : (Q++[a])++[z]∈P196.FinitePrefixSuccessors.cellCandidates
      (F.known (D.vertex (kept j)).phase)
      (F.known (D.vertex (kept j)).phase++(Q++[a])) 1 := by
    simp only [P196.FinitePrefixSuccessors.cellCandidates,List.take_left,
      List.drop_left,if_pos rfl,ite_true,ite_false,if_neg (by decide : ¬(1=0))]
    exact List.mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩
  have hs : ((Q++[a])++[z],d)∈P196.FinitePrefixSuccessors.successors
      (F.known (D.vertex (kept j)).phase)
      (F.known (D.vertex (kept j)).phase++(Q++[a])) 1 := by
    unfold P196.FinitePrefixSuccessors.successors
    apply List.mem_flatMap.mpr
    refine ⟨(Q++[a])++[z],hcells,?_⟩
    have hb : d=0 ∨ d=1 := by omega
    rcases hb with hd0 | hd1
    · rw [hd0]
      simp
    · rw [hd1]
      simp
  have hlookup : liftLookup D keepLookup
      ⟨clock ((D.vertex (kept j)).phase.val+1),(Q++[a])++[z],d⟩=
        some (joinIndex jnext f) := by
    simpa only [liftVertex,parent_join,fiber_join,htarget]
      using liftLookup_vertex D kept keepLookup keepInverse (joinIndex jnext f)
  simp only [candidateSuccessors,liftDomain,liftCache,liftVertex,parent_join]
  rw [hr,hcrop]
  exact List.mem_filterMap.mpr ⟨((Q++[a])++[z],d),hs,hlookup⟩

/-- Consequently the bare canonical fiber code cannot strictly decrease
on every successor of a crop1 source with a retained target parent.
This is an exact conditional obstruction, not a claim that such a parent
or any returning physical history exists. -/
theorem one_crop_no_strict_fiber_descent {depth k : Nat}
    (D : Domain depth) (F : ExactCache D) (S : SourcePorts D)
    (kept : Fin k → Fin D.count)
    (keepLookup : Fin D.count → Option (Fin k))
    (keepInverse : ∀ j, keepLookup (kept j)=some j)
    (j jnext : Fin k) (e : Fin 19) (Q : List Nat)
    (hraw : F.raw (kept j)=F.known (D.vertex (kept j)).phase++Q)
    (hcrop : F.crop (D.vertex (kept j)).phase=1)
    (c : Nat)
    (htarget : D.vertex (kept jnext)=
      ⟨clock ((D.vertex (kept j)).phase.val+1),
        Q++[childScalar D S kept j e],c⟩) :
    ∃ u∈candidateSuccessors (liftDomain D kept keepLookup keepInverse)
      (liftCache D F S kept keepLookup keepInverse) (joinIndex j e),
      e.val≤(fiberIndex u).val := by
  let f : Fin 19 := ⟨18,by decide⟩
  refine ⟨joinIndex jnext f,
    one_crop_retained_fiber_complete D F S kept keepLookup keepInverse
      j jnext e Q hraw hcrop c htarget f,?_⟩
  rw [fiber_join]
  have he := e.isLt
  change e.val≤18
  omega

/-- The already identified inlet-one retained ordinal. -/
def parent450 : Fin RetainedTreeRecovered.Depth5.retainedCount :=
  ⟨450,by decide⟩

/-- Reuse the exact literal-kept equalities from the corrected family.
This removes only reflexive count casts before the existing coordinate proof. -/
macro "existingResidualKept3Literal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixZeroCropFamily
    `NeutralNineCap.EightBulkSixZeroCropFamily.kept3_literal))

macro "existingResidualKept4Literal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixZeroCropFamily
    `NeutralNineCap.EightBulkSixZeroCropFamily.kept4_literal))

macro "existingResidualKept5Literal" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixZeroCropFamily
    `NeutralNineCap.EightBulkSixZeroCropFamily.kept5_literal))

private theorem parent450_vertex (hI : D2Inverse) :
    (domain5 hI).vertex (kept5 hI parent450)=
      ⟨clock 1,[10,2,11,14,6],1⟩ := by
  simp only [parent450,
    domain5,domain4,domain3,liftDomain,liftVertex,bitFin,
    fiberCell,fiberBit,existingResidualKept5Literal,
    existingResidualKept4Literal,existingResidualKept3Literal] <;>
    decide +kernel

/-- Every surviving original child of parent290 enters fibers0..2 over
parent450. This uses one symbolic scalar formula, not three new finite
source decisions; all original source and target domain semantics remain. -/
theorem parent290_surviving_fiber_contracts (hI : D2Inverse)
    (e : Fin 19) (u : Fin (domain6 hI).count)
    (hu : u∈candidateSuccessors (domain6 hI) (cache6 hI)
      (joinIndex parent290 e)) :
    16≤e.val ∧ parentIndex u=parent450 ∧
      (fiberIndex u).val≤2 ∧ (fiberIndex u).val<e.val := by
  apply zero_crop_shift_one_survivors_contract
    (domain5 hI) (cache5 hI) (ports5 hI) (kept5 hI)
    (candidateLookup5 hI) (inverse5 hI) parent290 parent450
    [10,2,11,14,6] _ _ _ _ _ _ _ _ _ e u hu
  · rfl
  · simpa only [existingResidualParentVertex hI]
      using existingResidualParentRaw hI
  · rw [existingResidualParentVertex hI]
    rfl
  · rw [existingResidualParentVertex hI]
  · exact (existingResidualParentPorts hI).1
  · exact (existingResidualParentPorts hI).2
  · rw [existingResidualParentVertex hI]
    rfl
  · simpa only [existingResidualParentVertex hI,Nat.zero_add]
      using existingResidualTargetMissing hI
  · simpa only [existingResidualParentVertex hI,Nat.zero_add]
      using parent450_vertex hI

#print axioms retained_target_fiber
#print axioms zero_crop_shift_one_survivors_contract
#print axioms parent290_surviving_fiber_contracts
#print axioms one_crop_retained_fiber_complete
#print axioms one_crop_no_strict_fiber_descent
end NeutralNineCap.EightBulkRetainedFiberTransfer
