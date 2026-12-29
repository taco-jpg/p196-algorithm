import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth6

/-!
A lower-depth lookup rejection eliminates an entire zero-crop child family.
The source parent remains an actual retained vertex, and every child index
belongs to the original production domain. Neither a saved CSR nor any
rank/out value is evaluated. The scalar-nine boundary is deliberately absent
from the one-inlet lemma: its two target bits project to different parents.

The concrete family below uses retained depth-five ordinal 290, candidate
3593. Its sixteen source indices are [5510,5526), beyond the separately
selected [2112,5184) native blocks. This file is source-only until its own
strict, same-object replay, and imported-type/axiom gates succeed.
-/
namespace NeutralNineCap.EightBulkSixZeroCropFamily

open P196.FiniteRankCertificate P196.PackedRankData
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkLiftedRawCache
open NeutralNineCap.EightBulkDepthChainProduction
open NeutralNineCap.EightBulkTwoColumnGraph

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000

/-- Existing accepted list-coordinate identity; no supplier is recompiled. -/
macro "existingFamilyAppendGetD" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCanonicalDomain
    `NeutralNineCap.EightBulkCanonicalDomain.append_getD))

/-- A target vertex is first decoded in the parent domain, then tested in
the parent's retained set. This is not a test of the source's retention. -/
def retainedTarget {depth k : Nat} (D : Domain depth)
    (keepLookup : Fin D.count → Option (Fin k)) (s : Vertex) :
    Option (Fin k) :=
  match D.lookup s with
  | none => none
  | some p => keepLookup p

/-- The same exact appended scalar used by the accepted lifted raw cache. -/
def childScalar {depth k : Nat} (D : Domain depth) (S : SourcePorts D)
    (kept : Fin k → Fin D.count) (j : Fin k) (e : Fin 19) : Nat :=
  appendedScalar (D.vertex (kept j))
    (S.lowExit (kept j)) (S.lastCoefficient (kept j))
    (fiberCell (bitFin D (kept j)) e)
    (fiberBit (bitFin D (kept j)) e)

private theorem erase_snoc {depth : Nat} (t : Fin 304)
    (Q : List Nat) (a b : Nat) (hQ : Q.length=depth) :
    eraseLast depth ⟨t,Q++[a],b⟩=⟨t,Q,(a+b)/10⟩ := by
  have ht : (Q++[a]).take depth=Q := List.take_left' hQ
  have hg : (Q++[a]).getD depth 0=a := by
    rw [←hQ]
    exact existingFamilyAppendGetD Q a
  change (⟨t,(Q++[a]).take depth,
    ((Q++[a]).getD depth 0+b)/10⟩ : Vertex)=_
  rw [ht,hg]

private theorem lift_lookup_none_of_parent {depth k : Nat}
    (D : Domain depth) (keepLookup : Fin D.count → Option (Fin k))
    (t : Fin 304) (Q : List Nat) (a b c : Nat)
    (hQ : Q.length=depth) (hc : (a+b)/10=c)
    (hm : retainedTarget D keepLookup ⟨t,Q,c⟩=none) :
    liftLookup D keepLookup ⟨t,Q++[a],b⟩=none := by
  unfold liftLookup
  rw [erase_snoc t Q a b hQ,hc]
  cases hp : D.lookup ⟨t,Q,c⟩ with
  | none => simp only [hp]
  | some p =>
      have hk : keepLookup p=none := by
        simpa only [retainedTarget,hp] using hm
      simp only [hp,hk]

/-- One rejected target-parent inlet eliminates both binary targets for
every child whose appended scalar is at most eight. All original cache,
crop, retained-source, and canonical-domain premises remain explicit. -/
theorem zero_crop_small_scalar_no_successors {depth k : Nat}
    (D : Domain depth) (F : ExactCache D) (S : SourcePorts D)
    (kept : Fin k → Fin D.count)
    (keepLookup : Fin D.count → Option (Fin k))
    (keepInverse : ∀ j, keepLookup (kept j)=some j)
    (j : Fin k) (e : Fin 19) (Q : List Nat)
    (hQ : Q.length=depth)
    (hraw : F.raw (kept j)=F.known (D.vertex (kept j)).phase++Q)
    (hcrop : F.crop (D.vertex (kept j)).phase=0)
    (hsmall : childScalar D S kept j e≤8)
    (hmiss : retainedTarget D keepLookup
      ⟨clock ((D.vertex (kept j)).phase.val+1),Q,0⟩=none) :
    candidateSuccessors (liftDomain D kept keepLookup keepInverse)
      (liftCache D F S kept keepLookup keepInverse) (joinIndex j e)=[] := by
  let a := childScalar D S kept j e
  have ha : a≤8 := hsmall
  have hr : liftedRaw D F S kept (joinIndex j e)=
      F.known (D.vertex (kept j)).phase++(Q++[a]) := by
    simp only [liftedRaw,parent_join,fiber_join,childScalar,a,hraw,
      List.append_assoc]
  have h0 : liftLookup D keepLookup
      ⟨clock ((D.vertex (kept j)).phase.val+1),Q++[a],0⟩=none :=
    lift_lookup_none_of_parent D keepLookup _ Q a 0 0 hQ (by omega) hmiss
  have h1 : liftLookup D keepLookup
      ⟨clock ((D.vertex (kept j)).phase.val+1),Q++[a],1⟩=none :=
    lift_lookup_none_of_parent D keepLookup _ Q a 1 0 hQ (by omega) hmiss
  simp only [candidateSuccessors,liftDomain,liftCache,liftVertex,parent_join]
  rw [hr,hcrop]
  simp [P196.FinitePrefixSuccessors.successors,
    P196.FinitePrefixSuccessors.cellCandidates,
    List.take_left,List.drop_left,if_pos rfl,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.filterMap_cons,List.filterMap_nil,
    h0,h1]

/-- This retained ordinal is part of the original depth-five literal tree. -/
def parent290 : Fin RetainedTreeRecovered.Depth5.retainedCount :=
  ⟨290,by decide⟩

/-- The production count casts are reflexive. Rewrite the functions before
the closed coordinate decisions so no D2Inverse proof remains in tree casts.
These equalities do not evaluate any retained entry. -/
private theorem kept3_literal (hI : D2Inverse) :
    kept3 hI=RetainedTreeRecovered.Depth3.kept := by
  rfl

private theorem kept4_literal (hI : D2Inverse) :
    kept4 hI=RetainedTreeRecovered.Depth4.kept := by
  rfl

private theorem kept5_literal (hI : D2Inverse) :
    kept5 hI=RetainedTreeRecovered.Depth5.kept := by
  rfl

private theorem parent290_vertex (hI : D2Inverse) :
    (domain5 hI).vertex (kept5 hI parent290)=
      ⟨⟨0,by decide⟩,[0,11,18,14,1],0⟩ := by
  simp only [parent290,
    domain5,domain4,domain3,liftDomain,liftVertex,bitFin,
    fiberCell,fiberBit,kept5_literal,kept4_literal,kept3_literal] <;>
    decide +kernel

/-- The source is not rejected during generation: its exact retained inverse
is consumed, and its canonical candidate index is exposed. -/
theorem parent290_present (hI : D2Inverse) :
    (kept5 hI parent290).val=3593 ∧
    candidateLookup5 hI (kept5 hI parent290)=some parent290 ∧
    (joinIndex parent290 ⟨0,by decide⟩).val=5510 ∧
    (domain6 hI).vertex (joinIndex parent290 ⟨0,by decide⟩)=
      ⟨⟨0,by decide⟩,[0,11,18,14,1,0],0⟩ := by
  refine ⟨rfl,inverse5 hI parent290,rfl,?_⟩
  change liftVertex (domain5 hI) (kept5 hI)
    (joinIndex parent290 ⟨0,by decide⟩)=_
  simp only [liftVertex,parent_join,fiber_join,bitFin,
    parent290_vertex,fiberCell,fiberBit] <;> rfl

private theorem parent290_raw (hI : D2Inverse) :
    (cache5 hI).raw (kept5 hI parent290)=
      (cache5 hI).known ⟨0,by decide⟩++[10,2,11,14,6] := by
  simp only [(cache5 hI).raw_eq,parent290_vertex,
    (cache5 hI).known_eq] <;> decide +kernel

private theorem parent290_ports (hI : D2Inverse) :
    (ports5 hI).lowExit (kept5 hI parent290)=0 ∧
    (ports5 hI).lastCoefficient (kept5 hI parent290)=1 := by
  simp only [(ports5 hI).lowExit_eq,(ports5 hI).lastCoefficient_eq,
    parent290_vertex] <;> decide +kernel

/-- The single concrete missing parent is candidate8011. Inlet1 instead
has candidate8012 and is retained, so it is not silently discarded. -/
private theorem target_parent_lookup_split (hI : D2Inverse) :
    (domain5 hI).lookup ⟨clock 1,[10,2,11,14,6],0⟩=
        some ⟨8011,by change 8011<382470; decide⟩ ∧
    (domain5 hI).lookup ⟨clock 1,[10,2,11,14,6],1⟩=
        some ⟨8012,by change 8012<382470; decide⟩ := by
  have hv :
      (domain5 hI).vertex ⟨8011,by change 8011<382470; decide⟩=
        ⟨clock 1,[10,2,11,14,6],0⟩ ∧
      (domain5 hI).vertex ⟨8012,by change 8012<382470; decide⟩=
        ⟨clock 1,[10,2,11,14,6],1⟩ := by
    simp only [
    domain5,domain4,domain3,liftDomain,liftVertex,bitFin,
    fiberCell,fiberBit,kept5_literal,kept4_literal,kept3_literal] <;>
      decide +kernel
  constructor
  · simpa only [hv.1] using
      (domain5 hI).inverse ⟨8011,by change 8011<382470; decide⟩
  · simpa only [hv.2] using
      (domain5 hI).inverse ⟨8012,by change 8012<382470; decide⟩

private theorem target_parent_retained_split (hI : D2Inverse) :
    candidateLookup5 hI ⟨8011,by change 8011<382470; decide⟩=none ∧
    candidateLookup5 hI ⟨8012,by change 8012<382470; decide⟩=
      some ⟨450,by decide⟩ := by
  change RetainedTreeRecovered.Depth5.candidateLookup ⟨8011,by decide⟩=none ∧
    RetainedTreeRecovered.Depth5.candidateLookup ⟨8012,by decide⟩=
      some ⟨450,by decide⟩
  decide +kernel

private theorem target8011_missing (hI : D2Inverse) :
    retainedTarget (domain5 hI) (candidateLookup5 hI)
      ⟨clock 1,[10,2,11,14,6],0⟩=none := by
  simp only [retainedTarget,(target_parent_lookup_split hI).1,
    (target_parent_retained_split hI).1]

private theorem parent290_small_scalar (hI : D2Inverse)
    (e : Fin 19) (he : e.val<16) :
    childScalar (domain5 hI) (ports5 hI) (kept5 hI) parent290 e≤8 := by
  have hb : bitFin (domain5 hI) (kept5 hI parent290)=⟨0,by decide⟩ := by
    apply Fin.ext
    change ((domain5 hI).vertex (kept5 hI parent290)).bit=0
    rw [parent290_vertex]
  unfold childScalar
  rw [parent290_vertex,(parent290_ports hI).1,(parent290_ports hI).2,hb]
  dsimp [appendedScalar,fiberCell,fiberBit,EightBulkRotation.phase]
  simp only [Nat.zero_add,Nat.add_zero]
  omega

/-- All sixteen are actual canonical source indices; only their targets
are removed. No rank or direction table is consulted. -/
theorem parent290_children_no_successors (hI : D2Inverse)
    (e : Fin 19) (he : e.val<16) :
    candidateSuccessors (domain6 hI) (cache6 hI)
      (joinIndex parent290 e)=[] := by
  apply zero_crop_small_scalar_no_successors
    (domain5 hI) (cache5 hI) (ports5 hI) (kept5 hI)
    (candidateLookup5 hI) (inverse5 hI) parent290 e [10,2,11,14,6]
  · rfl
  · simpa only [parent290_vertex] using parent290_raw hI
  · rw [parent290_vertex]
    rfl
  · exact parent290_small_scalar hI e he
  · simpa only [parent290_vertex,Nat.zero_add] using target8011_missing hI

/-- A structural sixteen-index production certificate. The same universal
D2 inverse and original sourceCheck6 occur in this public type. -/
theorem source5510_count16 (hI : D2Inverse) :
    ValidRange (sourceCheck6 hI) 5510 16 := by
  intro n hlo hhi
  let e : Fin 19 := ⟨n-5510,by omega⟩
  have he : e.val<16 := by
    dsimp only [e]
    omega
  have hn : n=(joinIndex parent290 e).val := by
    change n=19*290+(n-5510)
    omega
  rw [hn]
  unfold sourceCheck6
  have hi : (joinIndex parent290 e).val<(domain6 hI).count :=
    (joinIndex parent290 e).isLt
  rw [checkAt,dif_pos hi]
  change (candidateSuccessors (domain6 hI) (cache6 hI)
    (joinIndex parent290 e)).all _=true
  rw [parent290_children_no_successors hI e he]
  rfl

#print axioms zero_crop_small_scalar_no_successors
#print axioms parent290_present
#print axioms parent290_children_no_successors
#print axioms source5510_count16
end NeutralNineCap.EightBulkSixZeroCropFamily
