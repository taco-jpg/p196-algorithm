import P196.Agent107FoldedTransducer.Agent107TransducerOutput
import P196.X07AdaptiveZeros.TwoPredecessorLanguage

/-!
Executable finite-prefix product for the five original folded transducers
R -> P -> L -> K -> J -> I. The model keeps original State/Transition/emit,
including started and the nongrowth delay sentinel -1. No centre condition
or actual196 occurrence is asserted. The fixed words are the supplied
earlier-history prefixes. The existing neutral Route is used unchanged.
-/
namespace Direct196Overflow.AZeroFiveLayerStrip
open Agent107.FoldedTransducer (Transition emit initial nextState)
open N152CarrySeparation.NeutralRunInverse (Route canHold tile tick)
open X07AdaptiveZeros.RegularInverseLanguage (interval)
set_option autoImplicit false
set_option Elab.async false

abbrev FState := Agent107.FoldedTransducer.State

structure Node where
  r : FState
  p : FState
  l : FState
  k : FState
  j : FState
  route : Nat
  deriving DecidableEq

structure Column where
  r : FState
  p : FState
  l : FState
  k : FState
  j : FState
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  y : Nat

def Column.node (c : Column) (rho : Nat) : Node :=
  ⟨c.r,c.p,c.l,c.k,c.j,rho⟩

def RawColumn (s t : Node) (a b c d e y : Nat) : Prop :=
  Transition s.r a t.r ∧ emit s.r a t.r.high = b ∧
  Transition s.p b t.p ∧ emit s.p b t.p.high = c ∧
  Transition s.l c t.l ∧ emit s.l c t.l.high = d ∧
  Transition s.k d t.k ∧ emit s.k d t.k.high = e ∧
  Transition s.j e t.j ∧ emit s.j e t.j.high = y

def Fixed (i a b c d e y : Nat) : Prop :=
  (i < 3 → a = ([9,9,11] : List Nat).getD i 0) ∧
  (i < 3 → b = ([10,9,1] : List Nat).getD i 0) ∧
  (i < 4 → c = ([1,0,11,3] : List Nat).getD i 0) ∧
  (i < 4 → d = ([2,1,2,7] : List Nat).getD i 0) ∧
  (i < 4 → e = ([4,2,4,14] : List Nat).getD i 0) ∧
  (i < 6 → y = ([8,4,9,9,14,14] : List Nat).getD i 0)

instance (i a b c d e y : Nat) : Decidable (Fixed i a b c d e y) := by
  unfold Fixed
  infer_instance

local instance (s : Nat) : Decidable (canHold s) := by
  unfold canHold
  infer_instance

/-- All original one-cell successors, indexed only by their binary high port. -/
def one (s : FState) (a : Nat) : List (FState × Nat) :=
  (List.range 2).flatMap fun b =>
    let t := nextState s a b
    if Transition s a t then [(t,emit s a b)] else []

/-- Both alternatives are exactly constructors of the existing Route. -/
def routeNext (i rho a : Nat) : List Nat :=
  if i < 2 then [rho]
  else (if a = 9 ∧ canHold rho then [rho] else []) ++
    (if a = tile rho then [tick rho] else [])

def columns (s : Node) (a : Nat) : List Column :=
  (one s.r a).flatMap fun r =>
  (one s.p r.2).flatMap fun p =>
  (one s.l p.2).flatMap fun l =>
  (one s.k l.2).flatMap fun k =>
  (one s.j k.2).map fun j =>
    ⟨r.1,p.1,l.1,k.1,j.1,a,r.2,p.2,l.2,k.2,j.2⟩

def nexts (i : Nat) (s : Node) : List Node :=
  (List.range 19).flatMap fun a =>
    (columns s a).flatMap fun c =>
      if Fixed i c.a c.b c.c c.d c.e c.y then
        (routeNext i s.route c.y).map c.node
      else []

/-- Remove duplicate states only; no path or arithmetic predicate is weakened. -/
def unique : List Node → List Node
  | [] => []
  | s :: rest => if s ∈ rest then unique rest else s :: unique rest

private theorem mem_unique (x : Node) (xs : List Node) :
    x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp only [unique,List.not_mem_nil]
  | cons a rest ih =>
    by_cases ha : a ∈ rest
    · simp only [unique,if_pos ha,ih,List.mem_cons]
      constructor
      · intro hx
        exact Or.inr hx
      · intro hx
        rcases hx with rfl | hx
        · exact ha
        · exact hx
    · simp only [unique,if_neg ha,List.mem_cons,ih]

def initialNode : Node :=
  ⟨initial 1,initial 1,initial 0,initial 0,initial 0,1⟩

def reachable : Nat → List Node
  | 0 => [initialNode]
  | i + 1 => unique ((reachable i).flatMap (nexts i))

private theorem one_complete (s t : FState) (a : Nat)
    (ht : Transition s a t) :
    (t,emit s a t.high) ∈ one s a := by
  unfold one
  apply List.mem_flatMap.mpr
  refine ⟨t.high,List.mem_range.mpr (by have h := ht.2.2.1; omega),?_⟩
  have heq : nextState s a t.high = t := ht.2.2.2.2.symm
  simp only [heq,if_pos ht,List.mem_singleton]

private theorem columns_complete (s t : Node) (a b c d e y : Nat)
    (h : RawColumn s t a b c d e y) :
    (⟨t.r,t.p,t.l,t.k,t.j,a,b,c,d,e,y⟩ : Column) ∈ columns s a := by
  obtain ⟨hr,er,hp,ep,hl,el,hk,ek,hj,ej⟩ := h
  have mr : (t.r,b) ∈ one s.r a := by
    simpa only [er] using one_complete s.r t.r a hr
  have mp : (t.p,c) ∈ one s.p b := by
    simpa only [ep] using one_complete s.p t.p b hp
  have ml : (t.l,d) ∈ one s.l c := by
    simpa only [el] using one_complete s.l t.l c hl
  have mk : (t.k,e) ∈ one s.k d := by
    simpa only [ek] using one_complete s.k t.k d hk
  have mj : (t.j,y) ∈ one s.j e := by
    simpa only [ej] using one_complete s.j t.j e hj
  unfold columns
  apply List.mem_flatMap.mpr
  refine ⟨(t.r,b),mr,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(t.p,c),mp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(t.l,d),ml,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(t.k,e),mk,?_⟩
  exact List.mem_map.mpr ⟨(t.j,y),mj,rfl⟩

private theorem nexts_complete (i : Nat) (s t : Node) (a b c d e y : Nat)
    (h : RawColumn s t a b c d e y) (hf : Fixed i a b c d e y)
    (hr : t.route ∈ routeNext i s.route y) : t ∈ nexts i s := by
  unfold nexts
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by have ha := h.1.1; omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨⟨t.r,t.p,t.l,t.k,t.j,a,b,c,d,e,y⟩,
    columns_complete s t a b c d e y h,?_⟩
  dsimp only
  rw [if_pos hf]
  exact List.mem_map.mpr ⟨t.route,hr,by cases t; rfl⟩

private theorem reachable_next (i : Nat) (s t : Node)
    (hs : s ∈ reachable i) (ht : t ∈ nexts i s) :
    t ∈ reachable (i+1) := by
  rw [reachable,mem_unique]
  exact List.mem_flatMap.mpr ⟨s,hs,ht⟩

end Direct196Overflow.AZeroFiveLayerStrip
