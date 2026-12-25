import P196.NeutralNineCap.EightBulkBaseDomain
import P196.NeutralNineCap.EightBulkCanonicalDomain
import P196.NeutralNineCap.EightBulkPeriodicPrefixErasure
import P196.NeutralNineCap.EightBulkPrefixCertificateWalk

/-! Exact all-time domain coverage through the canonical hierarchy.
The parent graph's complete checks and zero-rank cover remain explicit.
No finite data or shortened temporal period is assumed. -/
namespace NeutralNineCap.EightBulkDomainHierarchy

open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPeriodicPrefixErasure
open NeutralNineCap.EightBulkPrefixCertificateWalk
open P196.FiniteRankCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

/-- The finite-domain quotient is exactly the existing same-row erasure. -/
theorem eraseLast_state (depth : Nat) (P : Nat → List Nat) (b : Nat → Nat)
    (t : Nat) (hl : (P t).length=depth+1) :
    eraseLast depth (stateAt P b t)=
      stateAt (erasedRows P) (erasedInlet P b) t := by
  simp only [eraseLast,stateAt,erasedRows,erasedInlet,
    List.dropLast_eq_take,List.getLast?_eq_getElem?,hl,Nat.add_sub_cancel,
    List.getD_eq_getElem?_getD]

/-- The full base domain covers every row of every depth-two walk. -/
theorem base_walk_covered (k : Nat) (P : Nat → List Nat) (b : Nat → Nat)
    (hw : PeriodicPrefixWalk 2 k P b) :
    ∀ t, ∃ i : Fin EightBulkBaseDomain.domain.count,
      EightBulkBaseDomain.domain.vertex i=stateAt P b t := by
  intro t
  have hl := (hw.1 t).1
  cases hp : P t with
  | nil => simp only [hp,List.length_nil] at hl; omega
  | cons x xs =>
    cases hxs : xs with
    | nil => simp only [hp,hxs,List.length_cons,List.length_nil] at hl; omega
    | cons y ys =>
      have hlen : ys.length=0 := by
        simp only [hp,hxs,List.length_cons] at hl
        omega
      have hys : ys=[] := List.length_eq_zero_iff.mp hlen
      have hrow : P t=[x,y] := by simpa only [hxs,hys] using hp
      have hx : x≤18 := (hw.1 t).2.1 x (by simp [hrow])
      have hy : y≤18 := (hw.1 t).2.1 y (by simp [hrow])
      obtain ⟨i,hi⟩ := EightBulkBaseDomain.base_covers
        (EightBulkTwoColumnGraph.clock t) x y (b t) hx hy (hw.1 t).2.2
      exact ⟨i,by simpa only [stateAt,hrow] using hi⟩

/-- Complete parent-domain coverage, genuine full-period rank transport,
and all nineteen same-carry fibers give complete child-domain coverage. -/
theorem lift_walk_covered {depth m : Nat} (hdepth : 0<depth)
    (D : Domain depth) (F : ExactCache D)
    (rank : Fin D.count → Nat) (out : Fin D.count → Bool)
    (checks : ∀ i, (candidateSuccessors D F i).all (edgeCheck rank out i)=true)
    (kept : Fin m → Fin D.count)
    (keptLookup : Fin D.count → Option (Fin m))
    (keep_inverse : ∀ j, keptLookup (kept j)=some j)
    (hzero : ∀ i, rank i=0 → ∃ j, kept j=i)
    (k : Nat) (P : Nat → List Nat) (b : Nat → Nat) (hk : 0<k)
    (hw : PeriodicPrefixWalk (depth+1) k P b)
    (hparent : ∀ t, ∃ i, D.vertex i=
      stateAt (erasedRows P) (erasedInlet P b) t) :
    ∀ t, ∃ i : Fin (liftDomain D kept keptLookup keep_inverse).count,
      (liftDomain D kept keptLookup keep_inverse).vertex i=stateAt P b t := by
  have he := periodic_prefix_erasure depth k P b hw
  let C := checkedGraph hdepth D F rank out checks
  have hret := periodic_walk_in_kept depth k (erasedRows P) (erasedInlet P b)
    hk he C m kept hzero hparent
  intro t
  obtain ⟨j,hj⟩ := hret t
  change D.vertex (kept j)=stateAt (erasedRows P) (erasedInlet P b) t at hj
  have hn : P t≠[] := by
    intro hnil
    have hl := (hw.1 t).1
    simp only [hnil,List.length_nil] at hl
    omega
  let z := (P t).getLast?.getD 0
  have hz : z≤18 := by
    simpa only [z,List.getLast?_eq_getLast hn,Option.getD_some] using
      (hw.1 t).2.1 _ (List.getLast_mem hn)
  have hphase : (D.vertex (kept j)).phase=EightBulkTwoColumnGraph.clock t :=
    congrArg Vertex.phase hj
  have hcells : (D.vertex (kept j)).cells=(P t).dropLast :=
    congrArg Vertex.cells hj
  have hbit : (D.vertex (kept j)).bit=(z+b t)/10 :=
    congrArg Vertex.bit hj
  have hsnoc : (P t).dropLast++[z]=P t := by
    simpa only [z,List.getLast?_eq_getLast hn,Option.getD_some] using
      List.dropLast_concat_getLast hn
  obtain ⟨i,hi⟩ := retained_fiber_covers D kept keptLookup keep_inverse
    j z (b t) hz (hw.1 t).2.2 hbit.symm
  refine ⟨i,?_⟩
  rw [hi,hphase,hcells,hsnoc]
  rfl

#print axioms eraseLast_state
#print axioms base_walk_covered
#print axioms lift_walk_covered
end NeutralNineCap.EightBulkDomainHierarchy
