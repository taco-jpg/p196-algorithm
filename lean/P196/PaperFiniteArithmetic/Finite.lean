import P196.Drafts.Agent9FiniteEnsembleMarkerCount.Agent9FiniteProducts

/-! Exact finite coordinate boxes and loop removal for the arithmetic
automaton in REPORT_201, Theorem 201.7. -/

namespace PaperFiniteArithmetic

open P196.Agent9.Ensemble

instance finFunctionDecidableEq {n : Nat} {α : Type} [DecidableEq α] :
    DecidableEq (Fin n → α) := fun f g =>
  if h : ∀ i, f i=g i then isTrue (funext h)
  else isFalse (fun he => h (congrFun he))

def choices {α : Type} : (n : Nat) → (Fin n → List α) → List (Fin n → α)
  | 0, _ => [Fin.elim0]
  | n+1, L => (L 0).flatMap fun a =>
      (choices n (fun i => L i.succ)).map (fun f => Fin.cases a f)

theorem mem_choices {α : Type} (n : Nat) (L : Fin n → List α) (f : Fin n → α) :
    f ∈ choices n L ↔ ∀ i, f i ∈ L i := by
  induction n with
  | zero =>
    have hf : f = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp only [choices, List.mem_singleton]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => hf⟩
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hm
      intro i
      refine Fin.cases ha (fun j => ?_) i
      exact (ih _ g).mp hg j
    · intro h
      apply List.mem_flatMap.mpr
      refine ⟨f 0,h 0,List.mem_map.mpr ⟨fun i => f i.succ,?_,?_⟩⟩
      · exact (ih _ _).mpr (fun i => h i.succ)
      · funext i
        exact Fin.cases rfl (fun _ => rfl) i

def natProduct : List Nat → Nat
  | [] => 1
  | a::as => a*natProduct as

theorem choices_length {α : Type} (n : Nat) (L : Fin n → List α) :
    (choices n L).length = natProduct (List.ofFn (fun i => (L i).length)) := by
  induction n with
  | zero => simp [choices,natProduct]
  | succ n ih =>
    rw [choices,length_flatMap_map,ih,List.ofFn_succ,natProduct]

theorem choices_nodup {α : Type} (n : Nat) (L : Fin n → List α)
    (h : ∀ i, (L i).Nodup) : (choices n L).Nodup := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    apply nodup_flatMap_map _ _ _ (h 0) (ih _ (fun i => h i.succ))
    intro a _ b _ f _ g _ he
    constructor
    · exact congrFun he 0
    · funext i
      exact congrFun he i.succ

def intRange (M : Nat) : List Int :=
  (List.range (2*M+1)).map (fun (k : Nat) => (k : Int)-(M : Int))

theorem mem_intRange (M : Nat) (x : Int) :
    x ∈ intRange M ↔ -(M : Int) ≤ x ∧ x ≤ (M : Int) := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have hk' := List.mem_range.mp hk
    omega
  · rintro ⟨hl,hu⟩
    apply List.mem_map.mpr
    refine ⟨(x+(M : Int)).toNat,List.mem_range.mpr (by omega),?_⟩
    omega

theorem intRange_length (M : Nat) : (intRange M).length = 2*M+1 := by
  simp [intRange]

theorem intRange_nodup (M : Nat) : (intRange M).Nodup := by
  unfold intRange
  apply List.Pairwise.map _ _ List.nodup_range
  intro a b hab he
  exact hab (by omega)

def box {m : Nat} (M : Fin m → Nat) : List (Fin m → Int) :=
  choices m (fun i => intRange (M i))

def boxCount {m : Nat} (M : Fin m → Nat) : Nat :=
  natProduct (List.ofFn (fun i => 2*M i+1))

theorem mem_box {m : Nat} (M : Fin m → Nat) (p : Fin m → Int) :
    p ∈ box M ↔ ∀ i, -(M i : Int) ≤ p i ∧ p i ≤ (M i : Int) := by
  simp only [box,mem_choices,mem_intRange]

theorem box_length {m : Nat} (M : Fin m → Nat) : (box M).length = boxCount M := by
  simp only [box,choices_length,intRange_length,boxCount]

theorem box_nodup {m : Nat} (M : Fin m → Nat) : (box M).Nodup :=
  choices_nodup _ _ (fun i => intRange_nodup (M i))

def Chain {V : Type} (R : V → V → Prop) : V → List V → V → Prop
  | s,[],t => s=t
  | s,v::vs,t => R s v ∧ Chain R v vs t

theorem chain_suffix {V : Type} {R : V → V → Prop} {s t x : V} {vs : List V}
    (h : Chain R s vs t) (hx : x ∈ s::vs) :
    ∃ ws, Chain R x ws t ∧ (x::ws).Sublist (s::vs) := by
  induction vs generalizing s with
  | nil =>
    have he : x=s := by simpa using hx
    subst x
    exact ⟨[],h,List.Sublist.refl _⟩
  | cons v vs ih =>
    rcases List.mem_cons.mp hx with he | hx
    · subst x
      exact ⟨v::vs,h,List.Sublist.refl _⟩
    · obtain ⟨ws,hw,hs⟩ := ih h.2 hx
      exact ⟨ws,hw,List.Sublist.cons s hs⟩

theorem chain_simple {V : Type} {R : V → V → Prop} {s t : V} {vs : List V}
    (h : Chain R s vs t) :
    ∃ ws, Chain R s ws t ∧ (s::ws).Nodup ∧ (s::ws).Sublist (s::vs) := by
  classical
  induction vs generalizing s with
  | nil => exact ⟨[],h,by simp,List.Sublist.refl _⟩
  | cons v vs ih =>
    obtain ⟨ws,hw,hn,hs⟩ := ih h.2
    by_cases hm : s ∈ v::ws
    · obtain ⟨us,hu,hsu⟩ := chain_suffix hw hm
      exact ⟨us,hu,hn.sublist hsu,hsu.trans (List.Sublist.cons s hs)⟩
    · exact ⟨v::ws,⟨h.1,hw⟩,List.nodup_cons.mpr ⟨hm,hn⟩,
        List.Sublist.cons₂ s hs⟩

theorem nodup_subset_length {V : Type} [DecidableEq V] (xs ys : List V)
    (hx : xs.Nodup) (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hx
    have hm : x ∈ ys := hsub (by simp)
    have ht : xs ⊆ ys.erase x := by
      intro y hy
      apply (List.mem_erase_of_ne (show y ≠ x by intro he; exact hnot (he ▸ hy))).mpr
      exact hsub (by simp [hy])
    have hl := ih (ys.erase x) hn ht
    have he := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

theorem finite_path_bound {V : Type} [DecidableEq V] (vertices : List V)
    {R : V → V → Prop} {s t : V} {vs : List V}
    (h : Chain R s vs t) (hv : s::vs ⊆ vertices) :
    ∃ ws, Chain R s ws t ∧ s::ws ⊆ vertices ∧ ws.length < vertices.length := by
  obtain ⟨ws,hw,hn,hs⟩ := chain_simple h
  have hsub : s::ws ⊆ vertices := fun _ hx => hv (hs.subset hx)
  have hl := nodup_subset_length _ _ hn hsub
  exact ⟨ws,hw,hsub,by simpa using hl⟩

end PaperFiniteArithmetic
