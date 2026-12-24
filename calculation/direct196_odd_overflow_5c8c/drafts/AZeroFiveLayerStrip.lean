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

private theorem route_cons_next (i s t a : Nat) (w : List Nat)
    (hi : 2 ≤ i) (h : Route s (a::w) t) :
    ∃ u, u ∈ routeNext i s a ∧ Route u w t := by
  cases h with
  | @hold s t w hc hr =>
    refine ⟨s,?_,hr⟩
    simp [routeNext,show ¬i<2 by omega,hc]
  | @move s t w hr =>
    refine ⟨tick s,?_,hr⟩
    simp [routeNext,show ¬i<2 by omega]

private theorem route_reachable (I : Nat → Nat) (path : Nat → Nat → Node)
    (hstep : ∀ i, i < 11 → ∀ s t,
      t ∈ routeNext i s (I i) → path i s ∈ reachable i →
      path (i+1) t ∈ reachable (i+1))
    (a n s t : Nat) (ha : 2 ≤ a) (hn : a+n ≤ 11)
    (hr : Route s (interval I a n) t)
    (hs : path a s ∈ reachable a) :
    path (a+n) t ∈ reachable (a+n) := by
  induction n generalizing a s with
  | zero =>
    change Route s [] t at hr
    cases hr
    simpa only [Nat.add_zero] using hs
  | succ n ih =>
    change Route s (I a :: interval I (a+1) n) t at hr
    obtain ⟨u,hu,hroute⟩ := route_cons_next a s t (I a)
      (interval I (a+1) n) ha hr
    have hnext := hstep a (by omega) s u hu hs
    have htail := ih (a:=a+1) (s:=u) (by omega) (by omega) hroute hnext
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htail

/-- Ordinary kernel evaluation of the explicitly defined successor lists.
No compiler evaluator, native decision procedure, or external table oracle
is used by this certificate. -/
theorem reachable_eleven_empty : reachable 11 = [] := by
  decide +kernel

/-- Eleven columns cannot simultaneously follow all five ORIGINAL
folded transitions, the six given row prefixes, and the existing neutral
Route from column 2. All paths retain their original initial states. -/
theorem eleven_columns_impossible
    (R P L K J I : Nat → Nat)
    (sR sP sL sK sJ : Nat → FState) (finish : Nat)
    (hR0 : sR 0 = initial 1) (hP0 : sP 0 = initial 1)
    (hL0 : sL 0 = initial 0) (hK0 : sK 0 = initial 0)
    (hJ0 : sJ 0 = initial 0)
    (hRt : ∀ i, i < 11 → Transition (sR i) (R i) (sR (i+1)))
    (hPt : ∀ i, i < 11 → Transition (sP i) (P i) (sP (i+1)))
    (hLt : ∀ i, i < 11 → Transition (sL i) (L i) (sL (i+1)))
    (hKt : ∀ i, i < 11 → Transition (sK i) (K i) (sK (i+1)))
    (hJt : ∀ i, i < 11 → Transition (sJ i) (J i) (sJ (i+1)))
    (hRe : ∀ i, i < 11 → emit (sR i) (R i) (sR (i+1)).high = P i)
    (hPe : ∀ i, i < 11 → emit (sP i) (P i) (sP (i+1)).high = L i)
    (hLe : ∀ i, i < 11 → emit (sL i) (L i) (sL (i+1)).high = K i)
    (hKe : ∀ i, i < 11 → emit (sK i) (K i) (sK (i+1)).high = J i)
    (hJe : ∀ i, i < 11 → emit (sJ i) (J i) (sJ (i+1)).high = I i)
    (hRp : ∀ i, i < 3 → R i = ([9,9,11] : List Nat).getD i 0)
    (hPp : ∀ i, i < 3 → P i = ([10,9,1] : List Nat).getD i 0)
    (hLp : ∀ i, i < 4 → L i = ([1,0,11,3] : List Nat).getD i 0)
    (hKp : ∀ i, i < 4 → K i = ([2,1,2,7] : List Nat).getD i 0)
    (hJp : ∀ i, i < 4 → J i = ([4,2,4,14] : List Nat).getD i 0)
    (hIp : ∀ i, i < 6 → I i = ([8,4,9,9,14,14] : List Nat).getD i 0)
    (hroute : Route 1 (interval I 2 9) finish) : False := by
  let path (i rho : Nat) : Node := ⟨sR i,sP i,sL i,sK i,sJ i,rho⟩
  have hstep : ∀ i, i < 11 → ∀ s t,
      t ∈ routeNext i s (I i) → path i s ∈ reachable i →
      path (i+1) t ∈ reachable (i+1) := by
    intro i hi s t ht hs
    apply reachable_next i (path i s) (path (i+1) t) hs
    apply nexts_complete i (path i s) (path (i+1) t)
      (R i) (P i) (L i) (K i) (J i) (I i)
    · exact ⟨hRt i hi,hRe i hi,hPt i hi,hPe i hi,
        hLt i hi,hLe i hi,hKt i hi,hKe i hi,hJt i hi,hJe i hi⟩
    · exact ⟨hRp i,hPp i,hLp i,hKp i,hJp i,hIp i⟩
    · exact ht
  have hstart : path 0 1 ∈ reachable 0 := by
    change (⟨sR 0,sP 0,sL 0,sK 0,sJ 0,1⟩ : Node) ∈ [initialNode]
    rw [hR0,hP0,hL0,hK0,hJ0]
    exact List.mem_singleton.mpr rfl
  have hfirst := hstep 0 (by decide) 1 1 (by simp [routeNext]) hstart
  have hsecond := hstep 1 (by decide) 1 1 (by simp [routeNext]) hfirst
  have hend : path 11 finish ∈ reachable 11 :=
    route_reachable I path hstep 2 9 1 finish
      (by decide) (by decide) hroute hsecond
  rw [reachable_eleven_empty] at hend
  exact List.not_mem_nil hend

#print axioms reachable_eleven_empty
#print axioms eleven_columns_impossible
end Direct196Overflow.AZeroFiveLayerStrip
