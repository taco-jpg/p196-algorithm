import P196.Certificates.Graphs.ClosedWalkBound.Cone
import P196.Automata.RootLanguages.AdjacentTransferCounts.Walks

/-! Exact edge support, multiplicities, and edge-copy sums. These bridges
retain parallel labels and count every traversal of the original walk. -/

namespace PaperClosedWalkBound

theorem sumOn_map {α β : Type} (xs : List α) (f : α → β) (g : β → Int) :
    sumOn (xs.map f) g=sumOn xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons,sumOn,ih]

theorem sumOn_index {α : Type} (xs : List α) (d : α) (f : α → Int) :
    sumOn (List.range xs.length) (fun j => f (xs.getD j d))=sumOn xs f := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons,List.range_succ_eq_map,sumOn,sumOn_map]
    simpa only [List.getD_cons_zero,List.getD_cons_succ] using congrArg (fun z => f a+z) ih

theorem sumOn_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Int) :
    sumOn (xs.flatMap f) g=sumOn xs (fun x => sumOn (f x) g) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons,sumOn_append,sumOn,ih]

theorem sumOn_replicate {α : Type} (n : Nat) (a : α) (f : α → Int) :
    sumOn (List.replicate n a) f=(n:Int)*f a := by
  induction n with
  | zero => simp only [List.replicate_zero,sumOn,Int.natCast_zero,Int.zero_mul]
  | succ n ih =>
    simp only [List.replicate_succ,sumOn,ih,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem sumOn_one {α : Type} (xs : List α) : sumOn xs (fun _ => 1)=(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [sumOn,ih,List.length_cons,Int.natCast_add,Int.natCast_one]; omega

def edgeSupport {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::as => if a∈edgeSupport as then edgeSupport as else a::edgeSupport as

theorem mem_edgeSupport {α : Type} [DecidableEq α] (xs : List α) (a : α) :
    a∈edgeSupport xs ↔ a∈xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    unfold edgeSupport
    split
    · rename_i hb
      constructor
      · intro h; exact List.mem_cons_of_mem _ ((ih a).mp h)
      · intro h
        rcases List.mem_cons.mp h with he | ht
        · exact he ▸ hb
        · exact (ih a).mpr ht
    · simpa only [List.mem_cons,ih a]

theorem edgeSupport_nodup {α : Type} [DecidableEq α] (xs : List α) :
    (edgeSupport xs).Nodup := by
  induction xs with
  | nil => simp [edgeSupport]
  | cons a as ih =>
    unfold edgeSupport
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem sumOn_counts {α : Type} [DecidableEq α] (support xs : List α)
    (hn : support.Nodup) (hs : xs⊆support) (f : α → Int) :
    sumOn support (fun a => (xs.count a:Int)*f a)=sumOn xs f := by
  induction xs with
  | nil => simp only [List.count_nil,Int.natCast_zero,Int.zero_mul,sumOn_zero,sumOn]
  | cons a as ih =>
    have ha : a∈support := hs (by simp)
    have ht : as⊆support := fun _ h => hs (by simp [h])
    have he (e : α) : ((a::as).count e:Int)*f e =
        (if e=a then f a else 0)+(as.count e:Int)*f e := by
      by_cases hea : e=a
      · subst e
        simp [Int.add_mul,Int.add_comm]
      · simp only [List.count_cons_of_ne (Ne.symm hea),if_neg hea,Int.zero_add]
    rw [sumOn_congr _ _ _ (fun e _ => he e),sumOn_add,sumOn_single _ hn,
      if_pos ha,ih ht,sumOn]

def edgeCopies {α : Type} (support : List α) (d : α) (k : Nat → Nat) : List α :=
  (List.range support.length).flatMap (fun j => List.replicate (k j) (support.getD j d))

theorem sumOn_edgeCopies {α : Type} (support : List α) (d : α)
    (k : Nat → Nat) (f : α → Int) :
    sumOn (edgeCopies support d k) f =
      sumOn (List.range support.length) (fun j => (k j:Int)*f (support.getD j d)) := by
  simp only [edgeCopies,sumOn_flatMap,sumOn_replicate]

theorem edgeCopies_support {α : Type} [DecidableEq α] (support : List α) (d : α)
    (k : Nat → Nat) (hk : ∀ j, j<support.length → 0<k j) (e : α) :
    e∈edgeCopies support d k ↔ e∈support := by
  constructor
  · intro he
    obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp he
    have hj' := List.mem_range.mp hj
    have heq := List.eq_of_mem_replicate hm
    rw [heq]
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',Option.getD_some]
      using List.getElem_mem (l:=support) hj'
  · intro he
    obtain ⟨j,hj,hget⟩ := List.getElem_of_mem he
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr hj,?_⟩
    have hd : support.getD j d=e := by
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] using hget
    rw [hd]
    exact List.mem_replicate.mpr ⟨by have hh:=hk j hj; omega,rfl⟩

theorem sumOn_indicator {α : Type} (xs : List α) (p : α → Bool) :
    sumOn xs (fun a => if p a then 1 else 0)=((xs.filter p).length:Int) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> simp [sumOn,List.filter_cons,hp,ih,Int.add_comm]

open P196.PaperAdjacentTransferCounts

def flow {V E : Type} [DecidableEq V] (G : FiniteGraph V E) (v : V) (e : E) : Int :=
  (if G.source e=v then 1 else 0)-(if G.target e=v then 1 else 0)

theorem flow_bound {V E : Type} [DecidableEq V] (G : FiniteGraph V E) (v : V) (e : E) :
    (flow G v e).natAbs≤1 := by
  unfold flow
  split <;> split <;> decide

theorem flow_filter_balance {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (xs : List E) (v : V) :
    sumOn xs (flow G v)=
      ((xs.filter (fun e => decide (G.source e=v))).length:Int)-
      ((xs.filter (fun e => decide (G.target e=v))).length:Int) := by
  unfold flow
  rw [sumOn_sub]
  rw [show sumOn xs (fun e => if G.source e=v then 1 else 0)=
      ((xs.filter (fun e => decide (G.source e=v))).length:Int) by
    simpa only [decide_eq_true_eq] using sumOn_indicator xs (fun e => decide (G.source e=v))]
  rw [show sumOn xs (fun e => if G.target e=v then 1 else 0)=
      ((xs.filter (fun e => decide (G.target e=v))).length:Int) by
    simpa only [decide_eq_true_eq] using sumOn_indicator xs (fun e => decide (G.target e=v))]

theorem chain_flow {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (s t v : V) (xs : List E) (h : G.Chain s t xs) :
    sumOn xs (flow G v)=(if s=v then 1 else 0)-(if t=v then 1 else 0) := by
  induction xs generalizing s with
  | nil => have he : s=t := h; subst s; simp [sumOn]
  | cons e es ih =>
    obtain ⟨_,hsource,htail⟩ := h
    rw [sumOn,ih (G.target e) htail]
    unfold flow
    rw [hsource]
    omega

theorem chain_edges {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (s t : V) (xs : List E) (h : G.Chain s t xs) : xs⊆G.edges := by
  induction xs generalizing s with
  | nil => simp
  | cons e es ih =>
    intro a ha
    rcases List.mem_cons.mp ha with he | ht
    · exact he ▸ h.1
    · exact ih _ h.2.2 ht

end PaperClosedWalkBound
