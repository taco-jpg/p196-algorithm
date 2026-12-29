import P196.UniformCapGluing.RightPrefixThreeRank

/-! Bounded local descent for the original 228-phase geometry. A starting
rank bounded by B needs checked edges only along walks of length less than B.
The finite starting bound and the selected local edge checks remain explicit
hypotheses. No global RankChecked3 certificate or finite table is assumed. -/
namespace N76RightPrefixThree
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- A walk of exactly d adjacent steps on the original 228-phase cycle. -/
inductive LocalPhaseReach3 (center : Fin 228) : Nat → Fin 228 → Prop
  | start : LocalPhaseReach3 center 0 center
  | forward {d : Nat} {t : Fin 228} :
      LocalPhaseReach3 center d t →
      LocalPhaseReach3 center (d+1) (nextPhase t)
  | backward {d : Nat} {t : Fin 228} :
      LocalPhaseReach3 center d t →
      LocalPhaseReach3 center (d+1) (cycPrev 228 (by decide) t)

/-- The source phases of edges incident to a phase reached before B steps.
The second disjunct includes the incoming edge, including 227 to 0. -/
def LocalEdgeWindow3 (center : Fin 228) (B : Nat) (t : Fin 228) : Prop :=
  ∃ d, d<B ∧
    (LocalPhaseReach3 center d t ∨ LocalPhaseReach3 center d (nextPhase t))

/-- The existing finite step condition restricted to one original phase. -/
def RankCheckedAt3 (rank : Rank3) (incoming : Incoming3) (t : Fin 228) : Prop :=
  ∀ (a b q : Fin 19)
    (e : Fin (if Six.moving t then 19 else 1)) (beta : Fin 2),
    RankStep3 rank incoming t a b q e beta

/-- Positive descent cannot persist within a budget bounding the initial
natural-number rank. Each step consumes one unit of that same budget. -/
theorem rank_zero_of_bounded_descent {α : Type} (r : α → Nat)
    (reach : Nat → α → Prop) (start : α) (B : Nat)
    (hstart : reach 0 start) (hbound : r start≤B)
    (hstep : ∀ d t, d<B → reach d t → 0<r t →
      ∃ s, reach (d+1) s ∧ 0<r s ∧ r s<r t) : r start=0 := by
  have impossible : ∀ n : Nat, ∀ d : Nat, ∀ t : α,
      d+n≤B → reach d t → r t=n → 0<n → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro d t hbudget hreach hn hp
      obtain ⟨s,hs,hpos,hlt⟩ := hstep d t (by omega) hreach (by omega)
      exact ih (r s) (by omega) (d+1) s (by omega) hs rfl hpos
  by_cases hz : r start=0
  · exact hz
  · exact False.elim (impossible (r start) 0 start (by omega) hstart rfl (by omega))

private theorem local_next_prev (t : Fin 228) :
    nextPhase (cycPrev 228 (by decide) t)=t := by
  apply Fin.ext
  change (((t.val+228-1)%228)+1)%228=t.val
  have ht := t.isLt
  omega

/-- Only edge hypotheses inside the bounded walk window are used. Incoming
and outgoing choices may vary at every visited phase. -/
theorem phase_rank_zero_of_local_edges (r : Fin 228 → Nat)
    (incoming : Fin 228 → Bool) (center : Fin 228) (B : Nat)
    (hbound : r center≤B)
    (hedge : ∀ t, LocalEdgeWindow3 center B t →
      (0<r t → incoming t=false →
        0<r (nextPhase t) ∧ r (nextPhase t)<r t) ∧
      (0<r (nextPhase t) → incoming (nextPhase t)=true →
        0<r t ∧ r t<r (nextPhase t))) : r center=0 := by
  apply rank_zero_of_bounded_descent r (LocalPhaseReach3 center) center B
    LocalPhaseReach3.start hbound
  intro d t hd hreach ht
  cases hv : incoming t with
  | false =>
    have he := (hedge t ⟨d,hd,Or.inl hreach⟩).1
    obtain ⟨hp,hlt⟩ := he ht hv
    exact ⟨nextPhase t,LocalPhaseReach3.forward hreach,hp,hlt⟩
  | true =>
    let p := cycPrev 228 (by decide) t
    have hnp : nextPhase p=t := local_next_prev t
    have hpw : LocalEdgeWindow3 center B p := by
      refine ⟨d,hd,Or.inr ?_⟩
      rw [hnp]
      exact hreach
    have he := (hedge p hpw).2
    rw [hnp] at he
    obtain ⟨hp,hlt⟩ := he ht hv
    exact ⟨p,LocalPhaseReach3.backward hreach,hp,hlt⟩

private theorem local_rank_edge_of_checked_at (rank : Rank3)
    (incoming : Incoming3) (t : Fin 228) (hc : RankCheckedAt3 rank incoming t)
    (a b q : Fin 19) (x y z : Nat)
    (he : LocalEdge3 (Six.high t) (Six.moving t) (sixValue 0 t.val)
      a b q x y z) : RankEdge3 rank incoming t a b q x y z := by
  obtain ⟨_,e,beta,he,hb,hm,hs⟩ := he
  have hep : e<(if Six.moving t then 19 else 1) := by
    cases hv : Six.moving t with
    | false => have hz := hm hv; simp [hv,hz]
    | true => simp [hv]; omega
  have hh := hc a b q ⟨e,hep⟩ ⟨beta,by omega⟩
  unfold RankStep3 at hh
  rw [hs] at hh
  exact hh

private theorem local_coeff_bound (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) (k : Nat) : coeff (R t) k≤18 := by
  have hb : bounded (R t) := by
    intro x hx
    exact (h t t.isLt).1 x (by simp [hx])
  unfold coeff
  cases he : (R t).drop k with
  | nil => simp
  | cons a T =>
    have hm : a∈(R t).drop k := by simp [he]
    exact hb a (List.mem_of_mem_drop hm)

/-- Apply bounded local descent to the accepted physical three-cell orbit.
The complete original Right228 hypothesis, variable widths at least four,
and the actual closing edge are retained. This rank table uses rotation zero. -/
theorem right228_prefix3_local_rank_zero (R : Nat → List Nat)
    (h : Right228 R 0) (hw : ∀ t : Fin 228, 4≤(R t).length)
    (rank : Rank3) (incoming : Incoming3) (center : Fin 228) (B : Nat)
    (hbound : rank center (coeff (R center) 0) (coeff (R center) 1)
      (coeff (R center) 2)≤B)
    (hc : ∀ t, LocalEdgeWindow3 center B t → RankCheckedAt3 rank incoming t) :
    rank center (coeff (R center) 0) (coeff (R center) 1)
      (coeff (R center) 2)=0 := by
  let A : Fin 228 → Fin 19 := fun t =>
    ⟨coeff (R t) 0,by have hh := local_coeff_bound R h t 0; omega⟩
  let C : Fin 228 → Fin 19 := fun t =>
    ⟨coeff (R t) 1,by have hh := local_coeff_bound R h t 1; omega⟩
  let Q : Fin 228 → Fin 19 := fun t =>
    ⟨coeff (R t) 2,by have hh := local_coeff_bound R h t 2; omega⟩
  let r : Fin 228 → Nat := fun t => rank t (A t) (C t) (Q t)
  let direction : Fin 228 → Bool := fun t => incoming t (A t) (C t) (Q t)
  change r center=0
  apply phase_rank_zero_of_local_edges r direction center B hbound
  intro t ht
  exact local_rank_edge_of_checked_at rank incoming t (hc t ht)
    (A t) (C t) (Q t) (A (nextPhase t)) (C (nextPhase t)) (Q (nextPhase t))
    (right228_prefix3_orbit R 0 h hw t)

/-- A concrete selected phase set may cover the local window. Its finite
coverage proof and all checked phase facts are explicit independent inputs. -/
theorem right228_prefix3_local_rank_zero_on (R : Nat → List Nat)
    (h : Right228 R 0) (hw : ∀ t : Fin 228, 4≤(R t).length)
    (rank : Rank3) (incoming : Incoming3) (center : Fin 228) (B : Nat)
    (selected : Fin 228 → Prop)
    (hbound : rank center (coeff (R center) 0) (coeff (R center) 1)
      (coeff (R center) 2)≤B)
    (hcover : ∀ t, LocalEdgeWindow3 center B t → selected t)
    (hc : ∀ t, selected t → RankCheckedAt3 rank incoming t) :
    rank center (coeff (R center) 0) (coeff (R center) 1)
      (coeff (R center) 2)=0 := by
  apply right228_prefix3_local_rank_zero R h hw rank incoming center B hbound
  intro t ht
  exact hc t (hcover t ht)

#print axioms rank_zero_of_bounded_descent
#print axioms phase_rank_zero_of_local_edges
#print axioms right228_prefix3_local_rank_zero
#print axioms right228_prefix3_local_rank_zero_on
end N76RightPrefixThree
