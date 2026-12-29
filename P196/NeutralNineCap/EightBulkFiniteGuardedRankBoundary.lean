import P196.NeutralNineCap.EightBulkGuardedHeadRank

/-! Quantitative finite boundaries for the original directional deletion rule.
Only one coherent finite path is used. The checks concern the SAME guarded
rank on both endpoints of each actual original Edge. No complete finite
certificate, returning cap, or occurrence in the 196 trajectory is asserted.
Correct-head states may retain rank zero or a positive raw rank. -/
namespace NeutralNineCap.EightBulkFiniteGuardedRankBoundary

open P196.FiniteRankCertificate
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkGuardedHeadRank
open NeutralNineCap.EightBulkRotation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

/-- The original two implications, restricted to the edges inside 0..T. -/
def DirectionalEdges (T : Nat) (rank : Nat → Nat) (out : Nat → Bool) : Prop :=
  ∀ s, s<T →
    (0<rank s → out s=true →
      0<rank (s+1) ∧ rank (s+1)<rank s) ∧
    (0<rank (s+1) → out (s+1)=false →
      0<rank s ∧ rank s<rank (s+1))

private theorem forward_distance (T : Nat)
    (rank : Nat → Nat) (out : Nat → Bool)
    (edges : DirectionalEdges T rank out) :
    ∀ d s, s+d≤T → 0<rank s → out s=true → d<rank s := by
  intro d
  induction d with
  | zero =>
    intro s hs hp ho
    exact hp
  | succ d ih =>
    intro s hs hp ho
    have edge := edges s (by omega)
    have hnext := edge.1 hp ho
    have onext : out (s+1)=true := by
      cases hv : out (s+1) with
      | false =>
        have hback := edge.2 hnext.1 hv
        omega
      | true => rfl
    have hrest := ih (s+1) (by omega) hnext.1 onext
    omega

private theorem backward_distance (T : Nat)
    (rank : Nat → Nat) (out : Nat → Bool)
    (edges : DirectionalEdges T rank out) :
    ∀ s, s≤T → 0<rank s → out s=false → s<rank s := by
  intro s
  induction s with
  | zero =>
    intro hs hp ho
    exact hp
  | succ s ih =>
    intro hs hp ho
    have edge := edges s (by omega)
    have hprev := edge.2 hp ho
    have oprev : out s=false := by
      cases hv : out s with
      | false => rfl
      | true =>
        have hforward := edge.1 hprev.1 hv
        omega
    have hrest := ih (by omega) hprev.1 oprev
    omega

/-- A positive rank reaches its chosen finite boundary before it can run out.
A false-to-true edge is permitted. A positive true-to-false edge is excluded
by the two original strict inequalities, which preserves the chosen direction. -/
theorem positive_rank_boundary (T : Nat)
    (rank : Nat → Nat) (out : Nat → Bool)
    (edges : DirectionalEdges T rank out)
    (s : Nat) (hs : s≤T) (hp : 0<rank s) :
    (out s=false ∧ s<rank s) ∨
      (out s=true ∧ T-s<rank s) := by
  cases ho : out s with
  | false =>
    exact Or.inl ⟨by simp only [ho],backward_distance T rank out edges s hs hp ho⟩
  | true =>
    exact Or.inr ⟨by simp only [ho],forward_distance T rank out edges (T-s) s
      (by omega) hp ho⟩

/-- A bound at the selected state suffices; no maximum is evaluated. -/
theorem rank_zero_between_boundaries (T : Nat)
    (rank : Nat → Nat) (out : Nat → Bool)
    (edges : DirectionalEdges T rank out)
    (s M : Nat) (hs : s≤T) (hbound : rank s≤M)
    (hleft : M≤s) (hright : s+M≤T) : rank s=0 := by
  by_cases hz : rank s=0
  · exact hz
  · have hp : 0<rank s := by omega
    rcases positive_rank_boundary T rank out edges s hs hp with h | h
    · omega
    · omega

private theorem original_path_edges {depth : Nat} (hdepth : 0<depth)
    (D : Domain depth) (F : ExactCache D)
    (rawRank : Fin D.count → Nat) (out : Fin D.count → Bool)
    (T : Nat) (path : Nat → Vertex) (index : Nat → Fin D.count)
    (cover : ∀ s, s≤T → D.vertex (index s)=path s)
    (steps : ∀ s, s<T → Edge (path s) (path (s+1)))
    (checks : ∀ s, s<T →
      (candidateSuccessors D F (index s)).all
        (edgeCheck (headGuardedRank D rawRank) out (index s))=true) :
    DirectionalEdges T (fun s => headGuardedRank D rawRank (index s))
      (fun s => out (index s)) := by
  intro s hs
  have hrel : Edge (D.vertex (index s)) (D.vertex (index (s+1))) := by
    rw [cover s (by omega),cover (s+1) (by omega)]
    exact steps s hs
  have hm := successors_complete hdepth D F (index s) (index (s+1)) hrel
  have hc := List.all_eq_true.mp (checks s hs) (index (s+1)) hm
  simpa only [edgeCheck,decide_eq_true_eq] using hc

/-- An actual offending head has positive guarded rank. Its original out bit
therefore identifies a boundary closer than that rank. Every decoded state
and every checked successor belongs to this same finite original path. -/
theorem offending_head_boundary {depth : Nat} (hdepth : 0<depth)
    (D : Domain depth) (F : ExactCache D)
    (rawRank : Fin D.count → Nat) (out : Fin D.count → Bool)
    (T : Nat) (path : Nat → Vertex) (index : Nat → Fin D.count)
    (cover : ∀ s, s≤T → D.vertex (index s)=path s)
    (steps : ∀ s, s<T → Edge (path s) (path (s+1)))
    (checks : ∀ s, s<T →
      (candidateSuccessors D F (index s)).all
        (edgeCheck (headGuardedRank D rawRank) out (index s))=true)
    (s : Nat) (hs : s≤T)
    (bad : (path s).cells.headD 0 ≠ (word (path s).phase.val).headD 0) :
    (out (index s)=false ∧ s<headGuardedRank D rawRank (index s)) ∨
      (out (index s)=true ∧ T-s<headGuardedRank D rawRank (index s)) := by
  have hp : 0<headGuardedRank D rawRank (index s) := by
    by_cases hz : headGuardedRank D rawRank (index s)=0
    · have hh := headGuardedRank_zero_head D rawRank (index s) hz
      rw [cover s hs] at hh
      exact False.elim (bad hh)
    · omega
  exact positive_rank_boundary T
    (fun t => headGuardedRank D rawRank (index t))
    (fun t => out (index t))
    (original_path_edges hdepth D F rawRank out T path index cover steps checks)
    s hs hp

/-- Interior head agreement needs the original guarded checks, not raw-rank
checks or a claimed decrease across every edge. The bound is an explicit premise. -/
theorem head_between_boundaries {depth : Nat} (hdepth : 0<depth)
    (D : Domain depth) (F : ExactCache D)
    (rawRank : Fin D.count → Nat) (out : Fin D.count → Bool)
    (T : Nat) (path : Nat → Vertex) (index : Nat → Fin D.count)
    (cover : ∀ s, s≤T → D.vertex (index s)=path s)
    (steps : ∀ s, s<T → Edge (path s) (path (s+1)))
    (checks : ∀ s, s<T →
      (candidateSuccessors D F (index s)).all
        (edgeCheck (headGuardedRank D rawRank) out (index s))=true)
    (s M : Nat) (hs : s≤T)
    (hbound : headGuardedRank D rawRank (index s)≤M)
    (hleft : M≤s) (hright : s+M≤T) :
    (path s).cells.headD 0=(word (path s).phase.val).headD 0 := by
  have hz := rank_zero_between_boundaries T
    (fun t => headGuardedRank D rawRank (index t))
    (fun t => out (index t))
    (original_path_edges hdepth D F rawRank out T path index cover steps checks)
    s M hs hbound hleft hright
  have hh := headGuardedRank_zero_head D rawRank (index s) hz
  rw [cover s hs] at hh
  exact hh

/-- Taking B=304 gives a whole quiet original clock block. The rank bound,
actual finite cover, original edges, and same-rank checks remain explicit.
This theorem does not supply a HeadRigid premise or an actual return. -/
theorem heads_on_middle_block {depth : Nat} (hdepth : 0<depth)
    (D : Domain depth) (F : ExactCache D)
    (rawRank : Fin D.count → Nat) (out : Fin D.count → Bool)
    (T : Nat) (path : Nat → Vertex) (index : Nat → Fin D.count)
    (cover : ∀ s, s≤T → D.vertex (index s)=path s)
    (steps : ∀ s, s<T → Edge (path s) (path (s+1)))
    (checks : ∀ s, s<T →
      (candidateSuccessors D F (index s)).all
        (edgeCheck (headGuardedRank D rawRank) out (index s))=true)
    (start B M : Nat)
    (hbound : ∀ u, u<B → headGuardedRank D rawRank (index (start+u))≤M)
    (hleft : M≤start) (hright : start+B+M≤T) :
    ∀ u, u<B →
      (path (start+u)).cells.headD 0=
        (word (path (start+u)).phase.val).headD 0 := by
  intro u hu
  exact head_between_boundaries hdepth D F rawRank out T path index
    cover steps checks (start+u) M (by omega) (hbound u hu)
    (by omega) (by omega)

#print axioms positive_rank_boundary
#print axioms rank_zero_between_boundaries
#print axioms offending_head_boundary
#print axioms head_between_boundaries
#print axioms heads_on_middle_block

end NeutralNineCap.EightBulkFiniteGuardedRankBoundary
