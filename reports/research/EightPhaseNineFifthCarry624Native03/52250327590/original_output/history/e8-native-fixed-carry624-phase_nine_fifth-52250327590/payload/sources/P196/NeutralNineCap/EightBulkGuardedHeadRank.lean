import P196.NeutralNineCap.EightBulkPrefixCertificateWalk

/-! Final head certification through a guarded rank.
Every complete successor check uses the guarded rank itself. A symbolic
zero-rank list supplies the existing periodic consumer's retained set;
no literal final kept array or separate retained-head census is assumed. -/
namespace NeutralNineCap.EightBulkGuardedHeadRank

open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPrefixCertificateWalk
open NeutralNineCap.EightBulkRotation
open P196.FiniteRankCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

private def zeroIndices (C : CheckedGraph Vertex Edge) : List (Fin C.count) :=
  (List.finRange C.count).filter (fun i => decide (C.rank i=0))

private def zeroKept (C : CheckedGraph Vertex Edge)
    (j : Fin (zeroIndices C).length) : Fin C.count :=
  (zeroIndices C)[j.val]'j.isLt

private theorem zero_cover (C : CheckedGraph Vertex Edge) :
    ∀ i, C.rank i=0 → ∃ j, zeroKept C j=i := by
  intro i hi
  have hm : i∈zeroIndices C := by
    apply List.mem_filter.mpr
    constructor
    · change i∈List.ofFn (fun x : Fin C.count => x)
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    · simp [hi]
  obtain ⟨j,hj,hji⟩ := List.mem_iff_getElem.mp hm
  exact ⟨⟨j,hj⟩,hji⟩

private theorem zeroKept_rank (C : CheckedGraph Vertex Edge)
    (j : Fin (zeroIndices C).length) : C.rank (zeroKept C j)=0 := by
  have hm : zeroKept C j∈zeroIndices C :=
    List.mem_iff_getElem.mpr ⟨j.val,j.isLt,rfl⟩
  have hb : decide (C.rank (zeroKept C j)=0)=true :=
    (List.mem_filter.mp hm).2
  exact of_decide_eq_true hb

/-- Reuse the already checked full-period argument with a symbolic
retained list. The actual all-time domain cover is still required. -/
theorem periodic_heads_of_zero_rank (depth k : Nat)
    (P : Nat → List Nat) (b : Nat → Nat) (hk : 0<k)
    (hw : PeriodicPrefixWalk depth k P b)
    (C : CheckedGraph Vertex Edge)
    (hcover : ∀ t, ∃ i, C.vertex i=stateAt P b t)
    (hhead : ∀ i, C.rank i=0 →
      (C.vertex i).cells.headD 0=(word (C.vertex i).phase.val).headD 0) :
    ∀ t, (P t).headD 0=(word t).headD 0 := by
  exact periodic_heads_of_checked_graph depth k P b hk hw C
    (zeroIndices C).length (zeroKept C) (zero_cover C) hcover
    (fun j => hhead (zeroKept C j) (zeroKept_rank C j))

/-- A raw zero survives only with the exact decoded reference head.
Positive raw ranks are preserved; rejected raw zeros become positive1. -/
def headGuardedRank {depth : Nat} (D : Domain depth)
    (rawRank : Fin D.count → Nat) (i : Fin D.count) : Nat :=
  if rawRank i=0 then
    if (D.vertex i).cells.headD 0=(word (D.vertex i).phase.val).headD 0
    then 0 else 1
  else rawRank i

theorem headGuardedRank_zero_head {depth : Nat} (D : Domain depth)
    (rawRank : Fin D.count → Nat) (i : Fin D.count)
    (h : headGuardedRank D rawRank i=0) :
    (D.vertex i).cells.headD 0=(word (D.vertex i).phase.val).headD 0 := by
  by_cases hr : rawRank i=0
  · by_cases hh : (D.vertex i).cells.headD 0=
        (word (D.vertex i).phase.val).headD 0
    · exact hh
    · rw [headGuardedRank, if_pos hr, if_neg hh] at h
      exact False.elim ((by decide : (1 : Nat) ≠ 0) h)
  · have he : rawRank i=0 := by simpa only [headGuardedRank,if_neg hr] using h
    exact False.elim (hr he)

/-- All exact original-prefix successors must satisfy their directional
rank inequalities using this SAME headGuardedRank. Raw-rank checks alone
do not discharge this premise. No concrete final retained list is needed. -/
theorem periodic_heads_of_guarded_rank {depth : Nat} (hdepth : 0<depth)
    (D : Domain depth) (F : ExactCache D)
    (rawRank : Fin D.count → Nat) (out : Fin D.count → Bool)
    (checks : ∀ i, (candidateSuccessors D F i).all
      (edgeCheck (headGuardedRank D rawRank) out i)=true)
    (k : Nat) (P : Nat → List Nat) (b : Nat → Nat) (hk : 0<k)
    (hw : PeriodicPrefixWalk depth k P b)
    (hcover : ∀ t, ∃ i, D.vertex i=stateAt P b t) :
    ∀ t, (P t).headD 0=(word t).headD 0 := by
  let C := checkedGraph hdepth D F (headGuardedRank D rawRank) out checks
  apply periodic_heads_of_zero_rank depth k P b hk hw C hcover
  intro i hi
  exact headGuardedRank_zero_head D rawRank i hi

#print axioms periodic_heads_of_zero_rank
#print axioms headGuardedRank_zero_head
#print axioms periodic_heads_of_guarded_rank
end NeutralNineCap.EightBulkGuardedHeadRank
