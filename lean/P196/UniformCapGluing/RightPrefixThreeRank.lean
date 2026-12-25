import P196.UniformCapGluing.RightPrefixThreeApplication

/-! Consume a finite three-cell descent certificate on the actual original
228-transition cap. No table or producer is trusted by this generic proof. -/
namespace N76RightPrefixThree
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev Rank3 := Fin 228 → Nat → Nat → Nat → Nat
abbrev Incoming3 := Fin 228 → Nat → Nat → Nat → Bool

def RankEdge3 (rank : Rank3) (incoming : Incoming3) (t : Fin 228)
    (a b q x y z : Nat) : Prop :=
  (0<rank t a b q → incoming t a b q=false →
    0<rank (nextPhase t) x y z ∧ rank (nextPhase t) x y z<rank t a b q) ∧
  (0<rank (nextPhase t) x y z → incoming (nextPhase t) x y z=true →
    0<rank t a b q ∧ rank t a b q<rank (nextPhase t) x y z)

def RankStep3 (rank : Rank3) (incoming : Incoming3) (t : Fin 228)
    (a b q e beta : Nat) : Prop :=
  match localStep3 (Six.high t) (Six.moving t) (sixValue 0 t.val) a b q e beta with
  | none => True
  | some (x,y,z) => RankEdge3 rank incoming t a b q x y z

def RankChecked3 (rank : Rank3) (incoming : Incoming3) : Prop :=
  ∀ (t : Fin 228) (a b q : Fin 19)
    (e : Fin (if Six.moving t then 19 else 1)) (beta : Fin 2),
    RankStep3 rank incoming t a b q e beta

private theorem rank_edge_of_local (rank : Rank3) (incoming : Incoming3)
    (hc : RankChecked3 rank incoming) (t : Fin 228) (a b q : Fin 19)
    (x y z : Nat)
    (he : LocalEdge3 (Six.high t) (Six.moving t) (sixValue 0 t.val)
      a b q x y z) : RankEdge3 rank incoming t a b q x y z := by
  obtain ⟨_,e,beta,he,hb,hm,hs⟩ := he
  have hep : e<(if Six.moving t then 19 else 1) := by
    cases hv : Six.moving t with
    | false => have hz := hm hv; simp [hv,hz]
    | true => simp [hv]; omega
  have hh := hc t a b q ⟨e,hep⟩ ⟨beta,by omega⟩
  unfold RankStep3 at hh
  rw [hs] at hh
  exact hh

private theorem next_prev : ∀ t : Fin 228,
    nextPhase (cycPrev 228 (by decide) t)=t := by
  decide +kernel

private theorem zero_of_descent (r : Fin 228 → Nat)
    (hd : ∀ t, 0<r t → ∃ s, 0<r s ∧ r s<r t) : ∀ t, r t=0 := by
  have impossible : ∀ n : Nat, ∀ t, r t=n → 0<n → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t hn hp
      obtain ⟨s,hs,hlt⟩ := hd t (by omega)
      exact ih (r s) (by omega) s rfl hs
  intro t
  by_cases hz : r t=0
  · exact hz
  · exact False.elim (impossible (r t) t rfl (by omega))

private theorem coeff_bound (R : Nat → List Nat) (h : Right228 R 0)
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

/-- Every actual cap lies in rank zero whenever all bounded local steps
satisfy the independently kernel-checked descent certificate. The original
closing edge is used in the incoming direction at phase zero. -/
theorem right228_prefix3_rank_zero (R : Nat → List Nat)
    (h : Right228 R 0) (hw : ∀ t : Fin 228, 4≤(R t).length)
    (rank : Rank3) (incoming : Incoming3)
    (hc : RankChecked3 rank incoming) :
    ∀ t, rank t (coeff (R t) 0) (coeff (R t) 1) (coeff (R t) 2)=0 := by
  let A : Fin 228 → Fin 19 := fun t => ⟨coeff (R t) 0,by have hh := coeff_bound R h t 0; omega⟩
  let B : Fin 228 → Fin 19 := fun t => ⟨coeff (R t) 1,by have hh := coeff_bound R h t 1; omega⟩
  let Q : Fin 228 → Fin 19 := fun t => ⟨coeff (R t) 2,by have hh := coeff_bound R h t 2; omega⟩
  have hed : ∀ t, RankEdge3 rank incoming t (A t) (B t) (Q t)
      (A (nextPhase t)) (B (nextPhase t)) (Q (nextPhase t)) := by
    intro t
    exact rank_edge_of_local rank incoming hc t (A t) (B t) (Q t)
      (A (nextPhase t)) (B (nextPhase t)) (Q (nextPhase t))
      (right228_prefix3_orbit R 0 h hw t)
  apply zero_of_descent (fun t => rank t (A t) (B t) (Q t))
  intro t ht
  cases hv : incoming t (A t) (B t) (Q t) with
  | false =>
    obtain ⟨hp,hl⟩ := (hed t).1 ht hv
    exact ⟨nextPhase t,hp,hl⟩
  | true =>
    let p := cycPrev 228 (by decide) t
    have hp := (hed p).2
    have he : nextPhase p=t := next_prev t
    rw [he] at hp
    obtain ⟨hpos,hlt⟩ := hp ht hv
    exact ⟨p,hpos,hlt⟩

#print axioms right228_prefix3_rank_zero
end N76RightPrefixThree

