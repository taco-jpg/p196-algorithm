import Std

/-! Complete finite multigraph walks and their exact matrix-power count.
Edges are data, so parallel carry realizations retain their multiplicity. -/
namespace P196.PaperAdjacentTransferCounts

def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

theorem total_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x, x ∈ xs → f x=g x) : total xs f=total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x+total xs f=g x+total xs g
    rw [h x (by simp),ih (by intro y hy; exact h y (by simp [hy]))]

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega

theorem total_mul_left {α : Type} (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun x => a*f x)=a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *; rw [ih]

theorem total_mul_right {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    total xs (fun x => f x*a)=total xs f*a := by
  simpa only [Nat.mul_comm] using total_mul_left xs a f

theorem total_zero {α : Type} (xs : List α) : total xs (fun _ => 0)=0 := by
  induction xs <;> simp_all [total]

theorem total_delta {V : Type} [DecidableEq V] (vs : List V) (hn : vs.Nodup)
    (v : V) (hv : v ∈ vs) (f : V → Nat) :
    total vs (fun u => if v=u then f u else 0)=f v := by
  induction vs with
  | nil => simp at hv
  | cons a vs ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hv with he | hv
    · subst a
      have hz : total vs (fun u => if v=u then f u else 0)=0 := by
        rw [total_congr vs _ (fun _ => 0) (by
          intro u hu
          have he : v≠u := by intro he; exact ha (he ▸ hu)
          simp [he]),total_zero]
      change (if v=v then f v else 0)+total vs (fun u => if v=u then f u else 0)=f v
      rw [if_pos rfl,hz,Nat.add_zero]
    · by_cases he : v=a
      · exact False.elim (ha (he ▸ hv))
      · have htail := ih hn hv
        simpa only [total,List.map_cons,List.sum_cons,if_neg he,Nat.zero_add] using htail

def matMul {V : Type} (vs : List V) (A B : V → V → Nat) (s t : V) : Nat :=
  total vs (fun u => A s u*B u t)

def matPower {V : Type} [DecidableEq V] (vs : List V) (A : V → V → Nat) :
    Nat → V → V → Nat
  | 0,s,t => if s=t then 1 else 0
  | k+1,s,t => matMul vs A (matPower vs A k) s t

def matrixTrace {V : Type} (vs : List V) (A : V → V → Nat) : Nat := total vs (fun v => A v v)

theorem matPower_one {V : Type} [DecidableEq V] (vs : List V) (hn : vs.Nodup)
    (A : V → V → Nat) (s t : V) (ht : t ∈ vs) : matPower vs A 1 s t=A s t := by
  change total vs (fun u => A s u*(if u=t then 1 else 0))=A s t
  rw [total_congr vs _ (fun u => if t=u then A s u else 0) (by
    intro u hu
    by_cases he : u=t
    · subst u; simp
    · simp [he,Ne.symm he])]
  exact total_delta vs hn t ht (A s)

theorem matPower_congr {V : Type} [DecidableEq V] (vs : List V) (A B : V → V → Nat)
    (hab : ∀ s, s ∈ vs → ∀ t, t ∈ vs → A s t=B s t) (k : Nat)
    (s t : V) (hs : s ∈ vs) (_ht : t ∈ vs) : matPower vs A k s t=matPower vs B k s t := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    apply total_congr
    intro u hu
    rw [hab s hs u hu,ih u hu]

theorem tracePower_congr {V : Type} [DecidableEq V] (vs : List V) (A B : V → V → Nat)
    (hab : ∀ s, s ∈ vs → ∀ t, t ∈ vs → A s t=B s t) (k : Nat) :
    matrixTrace vs (matPower vs A k)=matrixTrace vs (matPower vs B k) :=
  total_congr vs _ _ (fun s hs => matPower_congr vs A B hab k s s hs hs)

structure FiniteGraph (V E : Type) where
  vertices : List V
  edges : List E
  source : E → V
  target : E → V
  vertices_nodup : vertices.Nodup
  edges_nodup : edges.Nodup
  edge_vertices : ∀ e, e ∈ edges → source e ∈ vertices ∧ target e ∈ vertices

namespace FiniteGraph

variable {V E : Type} [DecidableEq V] (G : FiniteGraph V E)

def Chain (G : FiniteGraph V E) : V → V → List E → Prop
  | s,t,[] => s=t
  | s,t,e::es => e ∈ G.edges ∧ G.source e=s ∧ Chain G (G.target e) t es

def walks (G : FiniteGraph V E) : Nat → V → V → List (List E)
  | 0,s,t => if s=t then [[]] else []
  | k+1,s,t => G.edges.flatMap fun e =>
      if G.source e=s then (walks G k (G.target e) t).map (fun es => e::es) else []

theorem mem_walks (k : Nat) (s t : V) (es : List E) :
    es ∈ G.walks k s t ↔ es.length=k ∧ G.Chain s t es := by
  induction k generalizing s es with
  | zero => cases es <;> by_cases he : s=t <;> simp [walks,he,Chain]
  | succ k ih =>
    constructor
    · intro hm
      obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hm
      by_cases hs : G.source e=s
      · simp only [hs,↓reduceIte,List.mem_map] at hm
        obtain ⟨tail,ht,rfl⟩ := hm
        obtain ⟨hlen,hc⟩ := (ih _ tail).mp ht
        exact ⟨by simp [hlen],he,hs,hc⟩
      · simp [hs] at hm
    · rintro ⟨hlen,hc⟩
      cases es with
      | nil => simp at hlen
      | cons e es =>
        obtain ⟨he,hs,hc⟩ := hc
        exact List.mem_flatMap.mpr ⟨e,he,by
          simp only [hs,↓reduceIte,List.mem_map]
          exact ⟨es,(ih _ es).mpr ⟨by simpa using hlen,hc⟩,rfl⟩⟩

theorem walks_nodup (k : Nat) (s t : V) : (G.walks k s t).Nodup := by
  induction k generalizing s with
  | zero => by_cases he : s=t <;> simp [walks,he]
  | succ k ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro e he
      by_cases hs : G.source e=s
      · simp only [hs,↓reduceIte]
        exact List.Pairwise.map (fun es => e::es)
          (by intro a b h he; exact h (List.cons.inj he).2) (ih _)
      · simp [hs]
    · apply List.Pairwise.imp ?_ G.edges_nodup
      intro a b hab xs hx ys hy he
      by_cases ha : G.source a=s <;> by_cases hb : G.source b=s
      · simp only [ha,hb,↓reduceIte,List.mem_map] at hx hy
        obtain ⟨as,_,rfl⟩ := hx
        obtain ⟨bs,_,rfl⟩ := hy
        exact hab (List.cons.inj he).1
      · simp [hb] at hy
      · simp [ha] at hx
      · simp [ha] at hx

def edgeWeight (es : List E) (s t : V) : Nat :=
  total es (fun e => if G.source e=s ∧ G.target e=t then 1 else 0)

def weight (s t : V) : Nat := G.edgeWeight G.edges s t

theorem edgeWeight_filter (es : List E) (s t : V) :
    G.edgeWeight es s t=(es.filter (fun e => decide (G.source e=s ∧ G.target e=t))).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (if G.source e=s ∧ G.target e=t then 1 else 0)+G.edgeWeight es s t=_
    rw [ih]
    by_cases he : G.source e=s ∧ G.target e=t <;> simp [he,Nat.add_comm]

theorem group_targets (es : List E) (hs : ∀ e, e ∈ es → G.target e ∈ G.vertices)
    (s : V) (f : V → Nat) :
    total es (fun e => if G.source e=s then f (G.target e) else 0)=
      total G.vertices (fun v => G.edgeWeight es s v*f v) := by
  induction es with
  | nil => simp only [edgeWeight,total,List.map_nil,List.sum_nil,Nat.zero_mul];
            exact (total_zero G.vertices).symm
  | cons e es ih =>
    have htail := ih (by intro d hd; exact hs d (by simp [hd]))
    have hw (v : V) : G.edgeWeight (e::es) s v=
        (if G.source e=s ∧ G.target e=v then 1 else 0)+G.edgeWeight es s v := rfl
    simp only [hw,Nat.add_mul,total_add]
    rw [← htail]
    by_cases he : G.source e=s
    · have hd := total_delta G.vertices G.vertices_nodup (G.target e)
        (hs e (by simp)) f
      have hsum : total G.vertices (fun v =>
          (if G.source e=s ∧ G.target e=v then 1 else 0)*f v)=f (G.target e) := by
        rw [total_congr G.vertices _ (fun v => if G.target e=v then f v else 0) (by
          intro v hv
          by_cases h : G.target e=v <;> simp [he,h])]
        exact hd
      rw [hsum]
      simp only [total,List.map_cons,List.sum_cons,if_pos he]
    · have hsum : total G.vertices (fun v =>
          (if G.source e=s ∧ G.target e=v then 1 else 0)*f v)=0 := by
        simpa only [he,false_and,if_false,Nat.zero_mul] using total_zero G.vertices
      rw [hsum]
      simp only [total,List.map_cons,List.sum_cons,if_neg he,Nat.zero_add]

theorem walks_length (k : Nat) (s t : V) :
    (G.walks k s t).length=matPower G.vertices G.weight k s t := by
  induction k generalizing s with
  | zero => by_cases he : s=t <;> simp [walks,matPower,he]
  | succ k ih =>
    rw [walks,List.length_flatMap]
    change total G.edges (fun e =>
      (if G.source e=s then (G.walks k (G.target e) t).map (fun es => e::es) else []).length)=_
    rw [total_congr G.edges _ (fun e => if G.source e=s then matPower G.vertices G.weight k (G.target e) t else 0)
      (by intro e he; by_cases h : G.source e=s <;> simp [h,ih])]
    exact G.group_targets G.edges (fun e he => (G.edge_vertices e he).2) s
      (fun v => matPower G.vertices G.weight k v t)

def closedWalks (k : Nat) : List (V × List E) :=
  G.vertices.flatMap fun v => (G.walks k v v).map (fun es => (v,es))

theorem mem_closedWalks (k : Nat) (s : V) (es : List E) :
    (s,es) ∈ G.closedWalks k ↔ s ∈ G.vertices ∧ es.length=k ∧ G.Chain s s es := by
  simp only [closedWalks,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨v,hv,ds,hd,hv',rfl⟩
    subst v
    exact ⟨hv,(G.mem_walks k s s _).mp hd⟩
  · rintro ⟨hs,hlen,hc⟩
    exact ⟨s,hs,es,(G.mem_walks k s s es).mpr ⟨hlen,hc⟩,rfl,rfl⟩

theorem closedWalks_nodup (k : Nat) : (G.closedWalks k).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro v hv
    exact List.Pairwise.map (fun es => (v,es))
      (by intro a b h he; exact h (Prod.mk.inj he).2) (G.walks_nodup k v v)
  · apply List.Pairwise.imp ?_ G.vertices_nodup
    intro a b hab xs hx ys hy he
    obtain ⟨as,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨bs,_,rfl⟩ := List.mem_map.mp hy
    exact hab (Prod.mk.inj he).1

/-- This is the usual matrix trace with each entry derived as the
number of distinct edge data, rather than an assumed numerical weight. -/
theorem closedWalks_length (k : Nat) :
    (G.closedWalks k).length=matrixTrace G.vertices (matPower G.vertices G.weight k) := by
  rw [closedWalks,List.length_flatMap]
  apply total_congr
  intro v hv
  simp only [List.length_map,G.walks_length]

end FiniteGraph
end P196.PaperAdjacentTransferCounts
