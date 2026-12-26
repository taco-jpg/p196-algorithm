import P196.Boundaries.UniformCaps.PrefixGraph.Local
import Lean.Elab.Tactic.Omega

namespace N76UniformCapPrefixGraph
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def cycNext (N : Nat) (hN : 0<N) (t : Fin N) : Fin N :=
  ⟨(t.val+1)%N,Nat.mod_lt _ hN⟩

def cycPrev (N : Nat) (hN : 0<N) (t : Fin N) : Fin N :=
  ⟨(t.val+N-1)%N,Nat.mod_lt _ hN⟩

private theorem cycNext_prev (N : Nat) (hN : 0<N) (t : Fin N) :
    cycNext N hN (cycPrev N hN t)=t := by
  apply Fin.ext
  change ((t.val+N-1)%N+1)%N=t.val
  have ht := t.isLt
  by_cases hz : t.val=0
  · have he : t.val+N-1=N-1 := by omega
    rw [he,Nat.mod_eq_of_lt (show N-1<N by omega)]
    rw [show N-1+1=N by omega,Nat.mod_self,hz]
  · have he : t.val+N-1=(t.val-1)+N := by omega
    have hm : ((t.val-1)+N)%N=(t.val-1)%N := by
      simpa only [Nat.mod_self,Nat.add_zero,Nat.mod_mod] using
        (Nat.add_mod (t.val-1) N N)
    rw [he,hm]
    rw [Nat.mod_eq_of_lt (show t.val-1<N by omega)]
    rw [show t.val-1+1=t.val by omega,Nat.mod_eq_of_lt ht]

abbrev GraphRank (N : Nat) := Fin N → Nat → Nat → Nat
abbrev GraphDirection (N : Nat) := Fin N → Nat → Nat → Bool

/-- Every edge incident to a deleted vertex in its certified direction
leads to a strictly earlier deletion. Zero denotes a retained vertex. -/
def RankEdge (N : Nat) (hN : 0<N) (R : GraphRank N) (I : GraphDirection N)
    (t : Fin N) (a b y z : Nat) : Prop :=
  (0<R t a b → I t a b=false →
    0<R (cycNext N hN t) y z ∧ R (cycNext N hN t) y z<R t a b) ∧
  (0<R (cycNext N hN t) y z → I (cycNext N hN t) y z=true →
    0<R t a b ∧ R t a b<R (cycNext N hN t) y z)

def RankStep (N : Nat) (hN : 0<N)
    (H M : Fin N → Bool) (U : Fin N → Nat)
    (R : GraphRank N) (I : GraphDirection N)
    (t : Fin N) (a b e beta : Nat) : Prop :=
  match localStep (H t) (M t) (U t) a b e beta with
  | none => True
  | some (y,z) => RankEdge N hN R I t a b y z

def RankChecked (N : Nat) (hN : 0<N)
    (H M : Fin N → Bool) (U : Fin N → Nat)
    (R : GraphRank N) (I : GraphDirection N) : Prop :=
  ∀ (t : Fin N) (a b : Fin 19) (e : Fin (if M t then 19 else 1)) (beta : Fin 2),
    RankStep N hN H M U R I t a b e beta

def PrefixOrbit (N : Nat) (hN : 0<N)
    (H M : Fin N → Bool) (U : Fin N → Nat) (A B : Fin N → Fin 19) : Prop :=
  ∀ t, LocalEdge (H t) (M t) (U t)
    (A t) (B t) (A (cycNext N hN t)) (B (cycNext N hN t))

private theorem prefix_rank_edge (N : Nat) (hN : 0<N)
    (H M : Fin N → Bool) (U : Fin N → Nat)
    (R : GraphRank N) (I : GraphDirection N)
    (h : RankChecked N hN H M U R I)
    (A B : Fin N → Fin 19) (ho : PrefixOrbit N hN H M U A B) (t : Fin N) :
    RankEdge N hN R I t (A t) (B t) (A (cycNext N hN t)) (B (cycNext N hN t)) := by
  obtain ⟨e,beta,he,hb,hm,hs⟩ := ho t
  have he' : e<(if M t then 19 else 1) := by
    cases hv : M t with
    | false => have hz := hm hv; simp [hv,hz]
    | true => simp [hv]; omega
  have hc := h t (A t) (B t) ⟨e,he'⟩ ⟨beta,by omega⟩
  unfold RankStep at hc
  rw [hs] at hc
  exact hc

/-- The generic proof is independent of the producer of the finite rank
certificate. Only the kernel-checked local edge conditions are used. -/
theorem prefix_orbit_rank_zero (N : Nat) (hN : 0<N)
    (H M : Fin N → Bool) (U : Fin N → Nat)
    (R : GraphRank N) (I : GraphDirection N)
    (h : RankChecked N hN H M U R I)
    (A B : Fin N → Fin 19) (ho : PrefixOrbit N hN H M U A B) :
    ∀ t, R t (A t) (B t)=0 := by
  have impossible : ∀ n : Nat, ∀ t : Fin N, R t (A t) (B t)=n → 0<n → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t hn hp
      by_cases hd : I t (A t) (B t)=true
      · let p := cycPrev N hN t
        have hed := (prefix_rank_edge N hN H M U R I h A B ho p).2
        have hnp : cycNext N hN p=t := cycNext_prev N hN t
        rw [hnp] at hed
        obtain ⟨hpos,hlt⟩ := hed (by omega) hd
        exact ih (R p (A p) (B p)) (by omega) p rfl hpos
      · have hed := (prefix_rank_edge N hN H M U R I h A B ho t).1
        have hf : I t (A t) (B t)=false := by
          cases hv : I t (A t) (B t) with
          | false => rfl
          | true => exact False.elim (hd hv)
        obtain ⟨hpos,hlt⟩ := hed (by omega) hf
        exact ih (R (cycNext N hN t) (A (cycNext N hN t)) (B (cycNext N hN t)))
          (by omega) (cycNext N hN t) rfl hpos
  intro t
  by_cases hz : R t (A t) (B t)=0
  · exact hz
  · exact False.elim (impossible _ t rfl (by omega))

#print axioms prefix_orbit_rank_zero
end N76UniformCapPrefixGraph
