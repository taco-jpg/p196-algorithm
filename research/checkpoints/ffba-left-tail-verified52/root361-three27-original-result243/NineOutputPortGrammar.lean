import Lean.Elab.Command
import P196.OriginalCountObserver.QuietGapInverseStock

/-!
Exact all-length output-nine grammar for the original physical ports.
Finite tables are checked by ordinary kernel reduction; no unchecked
completeness premise or literal196 conclusion is supplied.
Accepted inverse-stock path/shape lemmas are reused by name only.
-/
namespace P196.OriginalCountObserver.NineOutputPortGrammar
open Lean Elab
open Lean.Elab.Command (modifyScope)
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

elab "use_nine_inverse " ids:ident* : command => do
  for id in ids do
    let nm := Lean.mkPrivateNameCore
      `P196.OriginalCountObserver.QuietGapInverseStock
      (`P196.OriginalCountObserver.QuietGapInverseStock ++ id.getId)
    let _ ← Lean.getConstInfo nm
    modifyScope fun scope =>
      { scope with openDecls := OpenDecl.explicit id.getId nm :: scope.openDecls }

use_nine_inverse port PortShape path_nil path_cons path_length
  path_end_shape path_append

abbrev Port := Fin 44


def portState (i : Port) : State :=
  match i.val with
  | 0 => ⟨0,0,0,(-1),true⟩
  | 1 => ⟨0,0,1,(-1),true⟩
  | 2 => ⟨0,1,0,(-1),true⟩
  | 3 => ⟨0,1,1,(-1),true⟩
  | 4 => ⟨1,0,0,0,true⟩
  | 5 => ⟨1,0,0,1,true⟩
  | 6 => ⟨1,0,0,2,true⟩
  | 7 => ⟨1,0,0,3,true⟩
  | 8 => ⟨1,0,0,4,true⟩
  | 9 => ⟨1,0,0,5,true⟩
  | 10 => ⟨1,0,0,6,true⟩
  | 11 => ⟨1,0,0,7,true⟩
  | 12 => ⟨1,0,0,8,true⟩
  | 13 => ⟨1,0,0,9,true⟩
  | 14 => ⟨1,0,1,0,true⟩
  | 15 => ⟨1,0,1,1,true⟩
  | 16 => ⟨1,0,1,2,true⟩
  | 17 => ⟨1,0,1,3,true⟩
  | 18 => ⟨1,0,1,4,true⟩
  | 19 => ⟨1,0,1,5,true⟩
  | 20 => ⟨1,0,1,6,true⟩
  | 21 => ⟨1,0,1,7,true⟩
  | 22 => ⟨1,0,1,8,true⟩
  | 23 => ⟨1,0,1,9,true⟩
  | 24 => ⟨1,1,0,0,true⟩
  | 25 => ⟨1,1,0,1,true⟩
  | 26 => ⟨1,1,0,2,true⟩
  | 27 => ⟨1,1,0,3,true⟩
  | 28 => ⟨1,1,0,4,true⟩
  | 29 => ⟨1,1,0,5,true⟩
  | 30 => ⟨1,1,0,6,true⟩
  | 31 => ⟨1,1,0,7,true⟩
  | 32 => ⟨1,1,0,8,true⟩
  | 33 => ⟨1,1,0,9,true⟩
  | 34 => ⟨1,1,1,0,true⟩
  | 35 => ⟨1,1,1,1,true⟩
  | 36 => ⟨1,1,1,2,true⟩
  | 37 => ⟨1,1,1,3,true⟩
  | 38 => ⟨1,1,1,4,true⟩
  | 39 => ⟨1,1,1,5,true⟩
  | 40 => ⟨1,1,1,6,true⟩
  | 41 => ⟨1,1,1,7,true⟩
  | 42 => ⟨1,1,1,8,true⟩
  | _ => ⟨1,1,1,9,true⟩

def nextPorts (i : Port) : List (Nat × Port) :=
  match i.val with
  | 0 => [(4,1)]
  | 1 => [(9,1),(14,3)]
  | 2 => [(4,0),(9,2)]
  | 3 => [(14,2)]
  | 4 => [(9,13)]
  | 5 => [(8,12),(8,23)]
  | 6 => [(7,11),(7,22)]
  | 7 => [(6,10),(6,21)]
  | 8 => [(5,9),(5,20)]
  | 9 => [(4,8),(4,19)]
  | 10 => [(3,7),(3,18)]
  | 11 => [(2,6),(2,17)]
  | 12 => [(1,5),(1,16)]
  | 13 => [(0,4),(0,15)]
  | 14 => [(9,14)]
  | 15 => [(18,32),(18,43)]
  | 16 => [(17,31),(17,42)]
  | 17 => [(16,30),(16,41)]
  | 18 => [(15,29),(15,40)]
  | 19 => [(14,28),(14,39)]
  | 20 => [(13,27),(13,38)]
  | 21 => [(12,26),(12,37)]
  | 22 => [(11,25),(11,36)]
  | 23 => [(10,24),(10,35)]
  | 24 => [(8,12),(8,23)]
  | 25 => [(7,11),(7,22)]
  | 26 => [(6,10),(6,21)]
  | 27 => [(5,9),(5,20)]
  | 28 => [(4,8),(4,19)]
  | 29 => [(3,7),(3,18)]
  | 30 => [(2,6),(2,17)]
  | 31 => [(1,5),(1,16)]
  | 32 => [(0,4),(0,15)]
  | 33 => [(9,33)]
  | 34 => [(18,32),(18,43)]
  | 35 => [(17,31),(17,42)]
  | 36 => [(16,30),(16,41)]
  | 37 => [(15,29),(15,40)]
  | 38 => [(14,28),(14,39)]
  | 39 => [(13,27),(13,38)]
  | 40 => [(12,26),(12,37)]
  | 41 => [(11,25),(11,36)]
  | 42 => [(10,24),(10,35)]
  | _ => [(9,34)]

def PhysicalPort (s : State) : Prop := ∃ i : Port, s = portState i

def component (i : Port) : Nat :=
  let s := portState i
  if s.overflow = 0 then 0
  else if s.low = 0 ∧ s.high = 1 ∧ s.delay = 0 then 6
  else if s.low = 1 ∧ s.high = 0 ∧ s.delay = 9 then 7
  else
    let c := (s.delay + Int.ofNat s.low - Int.ofNat s.high).toNat
    1 + min c (9-c)

private def anchor (c : Nat) : Port :=
  match c with
  | 0 => 0
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 14
  | _ => 33

private def toAnchor (i : Port) : List (Nat × Port) :=
  match i.val with
  | 0 => []
  | 1 => [(14,3),(14,2),(4,0)]
  | 2 => [(4,0)]
  | 3 => [(14,2),(4,0)]
  | 4 => []
  | 5 => []
  | 6 => []
  | 7 => []
  | 8 => []
  | 9 => [(4,8)]
  | 10 => [(3,7)]
  | 11 => [(2,6)]
  | 12 => [(1,5)]
  | 13 => [(0,4)]
  | 14 => []
  | 15 => [(18,32),(0,4)]
  | 16 => [(17,31),(1,5)]
  | 17 => [(16,30),(2,6)]
  | 18 => [(15,29),(3,7)]
  | 19 => [(14,28),(4,8)]
  | 20 => [(13,27),(5,9),(4,8)]
  | 21 => [(12,26),(6,10),(3,7)]
  | 22 => [(11,25),(7,11),(2,6)]
  | 23 => [(10,24),(8,12),(1,5)]
  | 24 => [(8,12),(1,5)]
  | 25 => [(7,11),(2,6)]
  | 26 => [(6,10),(3,7)]
  | 27 => [(5,9),(4,8)]
  | 28 => [(4,8)]
  | 29 => [(3,7)]
  | 30 => [(2,6)]
  | 31 => [(1,5)]
  | 32 => [(0,4)]
  | 33 => []
  | 34 => [(18,32),(0,4)]
  | 35 => [(17,31),(1,5)]
  | 36 => [(16,30),(2,6)]
  | 37 => [(15,29),(3,7)]
  | 38 => [(14,28),(4,8)]
  | 39 => [(13,27),(5,9),(4,8)]
  | 40 => [(12,26),(6,10),(3,7)]
  | 41 => [(11,25),(7,11),(2,6)]
  | 42 => [(10,24),(8,12),(1,5)]
  | _ => [(9,34),(18,32),(0,4)]

private def fromAnchor (i : Port) : List (Nat × Port) :=
  match i.val with
  | 0 => []
  | 1 => [(4,1)]
  | 2 => [(4,1),(14,3),(14,2)]
  | 3 => [(4,1),(14,3)]
  | 4 => []
  | 5 => []
  | 6 => []
  | 7 => []
  | 8 => []
  | 9 => [(5,9)]
  | 10 => [(6,10)]
  | 11 => [(7,11)]
  | 12 => [(8,12)]
  | 13 => [(9,13)]
  | 14 => []
  | 15 => [(9,13),(0,15)]
  | 16 => [(8,12),(1,16)]
  | 17 => [(7,11),(2,17)]
  | 18 => [(6,10),(3,18)]
  | 19 => [(5,9),(4,19)]
  | 20 => [(5,20)]
  | 21 => [(6,21)]
  | 22 => [(7,22)]
  | 23 => [(8,23)]
  | 24 => [(8,23),(10,24)]
  | 25 => [(7,22),(11,25)]
  | 26 => [(6,21),(12,26)]
  | 27 => [(5,20),(13,27)]
  | 28 => [(5,9),(4,19),(14,28)]
  | 29 => [(6,10),(3,18),(15,29)]
  | 30 => [(7,11),(2,17),(16,30)]
  | 31 => [(8,12),(1,16),(17,31)]
  | 32 => [(9,13),(0,15),(18,32)]
  | 33 => []
  | 34 => [(9,13),(0,15),(18,43),(9,34)]
  | 35 => [(8,23),(10,35)]
  | 36 => [(7,22),(11,36)]
  | 37 => [(6,21),(12,37)]
  | 38 => [(5,20),(13,38)]
  | 39 => [(5,9),(4,19),(14,39)]
  | 40 => [(6,10),(3,18),(15,40)]
  | 41 => [(7,11),(2,17),(16,41)]
  | 42 => [(8,12),(1,16),(17,42)]
  | _ => [(9,13),(0,15),(18,43)]

private def firstEdge (i : Port) : Nat × Port :=
  match i.val with
  | 0 => (4,1)
  | 1 => (9,1)
  | 2 => (4,0)
  | 3 => (14,2)
  | 4 => (9,13)
  | 5 => (8,12)
  | 6 => (7,11)
  | 7 => (6,10)
  | 8 => (5,9)
  | 9 => (4,8)
  | 10 => (3,7)
  | 11 => (2,6)
  | 12 => (1,5)
  | 13 => (0,4)
  | 14 => (9,14)
  | 15 => (18,32)
  | 16 => (17,31)
  | 17 => (16,30)
  | 18 => (15,29)
  | 19 => (14,28)
  | 20 => (13,27)
  | 21 => (12,26)
  | 22 => (11,25)
  | 23 => (10,24)
  | 24 => (8,12)
  | 25 => (7,11)
  | 26 => (6,10)
  | 27 => (5,9)
  | 28 => (4,8)
  | 29 => (3,7)
  | 30 => (2,6)
  | 31 => (1,5)
  | 32 => (0,4)
  | 33 => (9,33)
  | 34 => (18,32)
  | 35 => (17,31)
  | 36 => (16,30)
  | 37 => (15,29)
  | 38 => (14,28)
  | 39 => (13,27)
  | 40 => (12,26)
  | 41 => (11,25)
  | 42 => (10,24)
  | _ => (9,34)

abbrev FinishRow := Option Nat × Option Nat × Option Nat

def finishRows (i : Port) : List FinishRow :=
  match i.val with
  | 0 => [(none,none,none),(some 0,none,some 0),(some 2,none,some 4),(some 4,none,some 8),(some 6,none,some 12),(some 8,none,some 16)]
  | 1 => [(some 10,none,some 0),(some 12,none,some 4),(some 14,none,some 8),(some 16,none,some 12),(some 18,none,some 16)]
  | 2 => [(some 0,none,some 2),(some 2,none,some 6),(some 4,none,some 10),(some 6,none,some 14),(some 8,none,some 18)]
  | 3 => [(none,none,none),(some 10,none,some 2),(some 12,none,some 6),(some 14,none,some 10),(some 16,none,some 14),(some 18,none,some 18)]
  | 4 => [(none,none,some 0)]
  | 5 => [(none,none,some 2),(some 8,some 9,none)]
  | 6 => [(none,none,some 4)]
  | 7 => [(none,none,some 6),(some 6,some 9,none)]
  | 8 => [(none,none,some 8)]
  | 9 => [(none,none,some 10),(some 4,some 9,none)]
  | 10 => [(none,none,some 12)]
  | 11 => [(none,none,some 14),(some 2,some 9,none)]
  | 12 => [(none,none,some 16)]
  | 13 => [(none,none,some 18),(some 0,some 9,none)]
  | 14 => []
  | 15 => [(some 18,some 9,none)]
  | 16 => []
  | 17 => [(some 16,some 9,none)]
  | 18 => []
  | 19 => [(some 14,some 9,none)]
  | 20 => []
  | 21 => [(some 12,some 9,none)]
  | 22 => []
  | 23 => [(some 10,some 9,none)]
  | 24 => [(some 8,some 9,none)]
  | 25 => []
  | 26 => [(some 6,some 9,none)]
  | 27 => []
  | 28 => [(some 4,some 9,none)]
  | 29 => []
  | 30 => [(some 2,some 9,none)]
  | 31 => []
  | 32 => [(some 0,some 9,none)]
  | 33 => []
  | 34 => [(none,none,some 0),(some 18,some 9,none)]
  | 35 => [(none,none,some 2)]
  | 36 => [(none,none,some 4),(some 16,some 9,none)]
  | 37 => [(none,none,some 6)]
  | 38 => [(none,none,some 8),(some 14,some 9,none)]
  | 39 => [(none,none,some 10)]
  | 40 => [(none,none,some 12),(some 12,some 9,none)]
  | 41 => [(none,none,some 14)]
  | 42 => [(none,none,some 16),(some 10,some 9,none)]
  | _ => [(none,none,some 18)]


private def nextStates (i : Port) : List (Nat × State) :=
  (nextPorts i).map (fun e => (e.1,portState e.2))

private theorem ports_cover_checked :
    ∀ g l h : Fin 2, ∀ d : Fin 10, PhysicalPort (port g l h d) := by
  unfold PhysicalPort
  simp only [Fin.exists_iff]
  decide +kernel

private theorem nine_steps_checked :
    ∀ i : Port, ∀ q : Fin 19, ∀ b : Fin 2,
      (Transition (portState i) q.val
          (nextState (portState i) q.val b.val) ∧
        emit (portState i) q.val b.val = 9) ↔
      (q.val,nextState (portState i) q.val b.val) ∈ nextStates i := by
  decide +kernel

private theorem next_sound_checked :
    ∀ i : Port, ∀ e ∈ nextPorts i,
      Transition (portState i) e.1 (portState e.2) ∧
        emit (portState i) e.1 (portState e.2).high = 9 := by
  decide +kernel

private theorem component_edges_checked :
    ∀ i : Port, ∀ e ∈ nextPorts i, component i = component e.2 := by
  decide +kernel

private theorem component_bound_checked :
    ∀ i : Port, component i < 8 := by decide +kernel

private theorem first_edge_checked :
    ∀ i : Port, firstEdge i ∈ nextPorts i := by decide +kernel

private theorem edge_complete (i : Port) {q : Nat} {t : State}
    (he : Transition (portState i) q t)
    (hy : emit (portState i) q t.high = 9) :
    ∃ j : Port, (q,j) ∈ nextPorts i ∧ t = portState j := by
  let q' : Fin 19 := ⟨q, by have h := he.1; omega⟩
  let b : Fin 2 := ⟨t.high, by have h := he.2.2.1; omega⟩
  have ht := he.2.2.2.2
  have he' : Transition (portState i) q
      (nextState (portState i) q t.high) := by
    rw [← ht]
    exact he
  have hm := (nine_steps_checked i q' b).mp ⟨he',hy⟩
  change (q,nextState (portState i) q t.high) ∈ nextStates i at hm
  rw [← ht] at hm
  unfold nextStates at hm
  rcases List.mem_map.mp hm with ⟨⟨r,j⟩,hr,hpair⟩
  have hq : r = q := congrArg (fun e : Nat × State => e.1) hpair
  have hj : portState j = t := congrArg (fun e : Nat × State => e.2) hpair
  exact ⟨j,by simpa only [hq] using hr,hj.symm⟩

inductive NineWalk : Port → List Nat → Port → Prop
  | nil (i : Port) : NineWalk i [] i
  | cons {i j k : Port} {q : Nat} {xs : List Nat}
      (edge : (q,j) ∈ nextPorts i) (tail : NineWalk j xs k) :
      NineWalk i (q :: xs) k

private theorem walk_sound {i j : Port} {xs : List Nat}
    (hp : NineWalk i xs j) :
    PairPath (portState i) xs (List.replicate xs.length 9) (portState j) := by
  induction hp with
  | nil i => exact PairPath.nil _
  | @cons i j k q xs he hp ih =>
    have h := next_sound_checked i (q,j) he
    simpa only [List.length_cons,List.replicate_succ,h.2] using
      (PairPath.cons h.1 ih)


private theorem walk_complete (n : Nat) (i : Port)
    (xs : List Nat) (t : State)
    (hp : PairPath (portState i) xs (List.replicate n 9) t) :
    ∃ j : Port, t = portState j ∧ xs.length = n ∧ NineWalk i xs j := by
  induction n generalizing i xs t with
  | zero =>
    have h := path_nil hp
    rcases h with ⟨hxs,ht⟩
    subst xs
    exact ⟨i,ht.symm,rfl,NineWalk.nil i⟩
  | succ n ih =>
    have hp' : PairPath (portState i) xs (9 :: List.replicate n 9) t := hp
    rcases path_cons hp' with ⟨q,zs,u,hxs,he,hy,htail⟩
    rcases edge_complete i he hy with ⟨j,hj,hu⟩
    have htail' : PairPath (portState j) zs (List.replicate n 9) t := by
      rw [← hu]
      exact htail
    rcases ih j zs t htail' with ⟨k,hk,hlen,hw⟩
    refine ⟨k,hk,?_,?_⟩
    · simp only [hxs,List.length_cons,hlen]
    · rw [hxs]
      exact NineWalk.cons hj hw

def NineSuffix (s : State) (xs : List Nat) (t : State) : Prop :=
  ∃ i j : Port, s = portState i ∧ t = portState j ∧ NineWalk i xs j

theorem pair_path_nines_iff (s : State) (xs : List Nat) (n : Nat) (t : State)
    (hs : PhysicalPort s) :
    PairPath s xs (List.replicate n 9) t ↔
      xs.length = n ∧ NineSuffix s xs t := by
  constructor
  · intro hp
    rcases hs with ⟨i,hi⟩
    have hp' : PairPath (portState i) xs (List.replicate n 9) t := by
      rw [← hi]
      exact hp
    rcases walk_complete n i xs t hp' with ⟨j,hj,hlen,hw⟩
    exact ⟨hlen,i,j,hi,hj,hw⟩
  · rintro ⟨hlen,i,j,hi,hj,hw⟩
    have hp := walk_sound hw
    simpa only [hi,hj,hlen] using hp

theorem nonempty_original_prefix_port (b : Nat) (hb : b ≤ 1)
    (xs ys : List Nat) (t : State)
    (hp : PairPath (initial b) xs ys t) (hne : ys ≠ []) :
    PhysicalPort t := by
  have hxs : xs ≠ [] := by
    intro hx
    subst xs
    cases hp
    exact hne rfl
  have hs := path_end_shape hp hb (by simp [initial]) hxs
  rcases hs with ⟨g,l,h,d,ht⟩
  rw [ht]
  exact ports_cover_checked g l h d


private def routeCheck : Port → List (Nat × Port) → Port → Bool
  | i, [], j => decide (i = j)
  | i, e :: es, j => decide (e ∈ nextPorts i) && routeCheck e.2 es j

private theorem anchor_routes_checked :
    ∀ i : Port,
      routeCheck i (toAnchor i) (anchor (component i)) = true ∧
      routeCheck (anchor (component i)) (fromAnchor i) i = true ∧
      (toAnchor i).length ≤ 3 ∧ (fromAnchor i).length ≤ 4 := by
  decide +kernel

private theorem route_sound (es : List (Nat × Port)) (i j : Port)
    (h : routeCheck i es j = true) :
    NineWalk i (es.map Prod.fst) j := by
  induction es generalizing i with
  | nil =>
    change decide (i = j) = true at h
    have hij : i = j := of_decide_eq_true h
    subst j
    exact NineWalk.nil i
  | cons e es ih =>
    change (decide (e ∈ nextPorts i) && routeCheck e.2 es j) = true at h
    have hh := (Bool.and_eq_true _ _).mp h
    exact NineWalk.cons (of_decide_eq_true hh.1) (ih e.2 hh.2)

private theorem walk_append {i j k : Port} {xs ys : List Nat}
    (hx : NineWalk i xs j) (hy : NineWalk j ys k) :
    NineWalk i (xs ++ ys) k := by
  induction hx with
  | nil => exact hy
  | cons he hp ih => exact NineWalk.cons he (ih hy)

theorem nine_walk_component {i j : Port} {xs : List Nat}
    (hp : NineWalk i xs j) : component i = component j := by
  induction hp with
  | nil => rfl
  | @cons i j k q xs he hp ih =>
    exact (component_edges_checked i (q,j) he).trans ih

theorem component_connected_iff (i j : Port) :
    component i = component j ↔
      ∃ xs : List Nat, NineWalk i xs j ∧ xs.length ≤ 7 := by
  constructor
  · intro hc
    have hi := anchor_routes_checked i
    have hj := anchor_routes_checked j
    have hl := route_sound (toAnchor i) i (anchor (component i)) hi.1
    have hr : NineWalk (anchor (component i)) ((fromAnchor j).map Prod.fst) j := by
      simpa only [hc] using
        (route_sound (fromAnchor j) (anchor (component j)) j hj.2.1)
    refine ⟨(toAnchor i).map Prod.fst ++ (fromAnchor j).map Prod.fst,
      walk_append hl hr,?_⟩
    simpa only [List.length_append,List.length_map] using
      (Nat.add_le_add hi.2.2.1 hj.2.2.2)
  · rintro ⟨xs,hp,_⟩
    exact nine_walk_component hp

theorem every_port_recurrent (i : Port) :
    ∃ xs : List Nat, xs ≠ [] ∧ xs.length ≤ 8 ∧
      PairPath (portState i) xs (List.replicate xs.length 9) (portState i) := by
  let e := firstEdge i
  have he : e ∈ nextPorts i := first_edge_checked i
  have hc := component_edges_checked i e he
  rcases (component_connected_iff e.2 i).mp hc.symm with ⟨xs,hp,hlen⟩
  refine ⟨e.1 :: xs,?_,?_,walk_sound (NineWalk.cons he hp)⟩
  · intro h
    cases h
  · simp only [List.length_cons]
    omega


private theorem finish_complete_checked :
    ∀ i : Port, ∀ odd : Bool, ∀ v : Fin 19,
      let c := if odd then some v.val else none
      (Terminal (portState i) c ∧
        (terminalExtra (portState i) c = none ∨
         terminalExtra (portState i) c = some 9)) ↔
      (c,terminalExtra (portState i) c,terminalCenter (portState i) c)
        ∈ finishRows i := by
  decide +kernel

private theorem finish_sound_checked :
    ∀ i : Port, ∀ r ∈ finishRows i,
      Terminal (portState i) r.1 ∧
      terminalExtra (portState i) r.1 = r.2.1 ∧
      terminalCenter (portState i) r.1 = r.2.2 ∧
      (r.2.1 = none ∨ r.2.1 = some 9) := by
  decide +kernel

private theorem finish_component_checked :
    ∀ i : Port, ∀ r ∈ finishRows i, component i < 6 := by
  decide +kernel

theorem nine_finish_iff (i : Port) (c e z : Option Nat) :
    (Terminal (portState i) c ∧
      terminalExtra (portState i) c = e ∧
      terminalCenter (portState i) c = z ∧
      (e = none ∨ e = some 9)) ↔
      (c,e,z) ∈ finishRows i := by
  constructor
  · rintro ⟨ht,he,hz,hh⟩
    have hh' : terminalExtra (portState i) c = none ∨
        terminalExtra (portState i) c = some 9 := by
      simpa only [he] using hh
    have hm : (c,terminalExtra (portState i) c,
        terminalCenter (portState i) c) ∈ finishRows i := by
      cases c with
      | none => exact (finish_complete_checked i false 0).mp ⟨ht,hh'⟩
      | some v =>
        have hv : v ≤ 18 := ht.2.1
        let v' : Fin 19 := ⟨v,by omega⟩
        exact (finish_complete_checked i true v').mp ⟨ht,hh'⟩
    simpa only [he,hz] using hm
  · intro hm
    exact finish_sound_checked i (c,e,z) hm

private theorem singleton_append_nines (ys : List Nat) (a n : Nat)
    (he : ys ++ [a] = List.replicate n 9) :
    a = 9 ∧ ys = List.replicate ys.length 9 := by
  induction ys generalizing n with
  | nil =>
    cases n with
    | zero => cases he
    | succ n =>
      change a :: [] = 9 :: List.replicate n 9 at he
      exact ⟨(List.cons.inj he).1,rfl⟩
  | cons y ys ih =>
    cases n with
    | zero => cases he
    | succ n =>
      change y :: (ys ++ [a]) = 9 :: List.replicate n 9 at he
      have hh := List.cons.inj he
      obtain ⟨ha,hys⟩ := ih n hh.2
      refine ⟨ha,?_⟩
      change y :: ys = 9 :: List.replicate ys.length 9
      rw [hh.1]
      exact congrArg (List.cons 9) hys

private theorem append_nines (ys : List Nat) (e : Option Nat) (n : Nat)
    (he : ys ++ e.toList = List.replicate n 9) :
    ys = List.replicate ys.length 9 ∧ (e = none ∨ e = some 9) := by
  cases e with
  | none =>
    change ys ++ [] = List.replicate n 9 at he
    rw [List.append_nil] at he
    have hlen := congrArg List.length he
    simp only [List.length_replicate] at hlen
    refine ⟨?_,Or.inl rfl⟩
    rw [hlen]
    exact he
  | some a =>
    change ys ++ [a] = List.replicate n 9 at he
    obtain ⟨ha,hy⟩ := singleton_append_nines ys a n he
    exact ⟨hy,Or.inr (congrArg some ha)⟩

private theorem replicate_last (n : Nat) :
    List.replicate (n+1) 9 = List.replicate n 9 ++ [9] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons 9) ih

private theorem nines_append_extra (m : Nat) (e : Option Nat)
    (he : e = none ∨ e = some 9) :
    List.replicate m 9 ++ e.toList =
      List.replicate (m + e.toList.length) 9 := by
  rcases he with rfl | rfl
  · simp only [Option.toList,List.length_nil,Nat.add_zero,List.append_nil]
  · change List.replicate m 9 ++ [9] = List.replicate (m+1) 9
    exact (replicate_last m).symm


def FinishedNineSuffix (s : State) (xs : List Nat) (n : Nat)
    (t : State) (c z : Option Nat) : Prop :=
  ∃ i j : Port, ∃ e : Option Nat,
    s = portState i ∧ t = portState j ∧ NineWalk i xs j ∧
    (c,e,z) ∈ finishRows j ∧ n = xs.length + e.toList.length

theorem finished_nines_iff (s : State) (xs : List Nat) (n : Nat)
    (t : State) (c z : Option Nat) (hs : PhysicalPort s) :
    (∃ ys : List Nat, PairPath s xs ys t ∧ Terminal t c ∧
      ys ++ (terminalExtra t c).toList = List.replicate n 9 ∧
      terminalCenter t c = z) ↔
    FinishedNineSuffix s xs n t c z := by
  constructor
  · rintro ⟨ys,hp,ht,heq,hcenter⟩
    obtain ⟨hy,hextra⟩ := append_nines ys (terminalExtra t c) n heq
    rcases hs with ⟨i,hi⟩
    have hp' : PairPath (portState i) xs (List.replicate ys.length 9) t := by
      rw [← hi,← hy]
      exact hp
    rcases walk_complete ys.length i xs t hp' with ⟨j,hj,hlen,hw⟩
    have hf : (c,terminalExtra t c,z) ∈ finishRows j := by
      apply (nine_finish_iff j c (terminalExtra t c) z).mp
      refine ⟨?_,?_,?_,hextra⟩
      · simpa only [hj] using ht
      · rw [hj]
      · simpa only [hj] using hcenter
    refine ⟨i,j,terminalExtra t c,hi,hj,hw,hf,?_⟩
    have hh := congrArg List.length heq
    simp only [List.length_append,List.length_replicate] at hh
    omega
  · rintro ⟨i,j,e,hi,hj,hw,hf,hlen⟩
    have hp := walk_sound hw
    have ht := (nine_finish_iff j c e z).mpr hf
    refine ⟨List.replicate xs.length 9,?_,?_,?_,?_⟩
    · simpa only [hi,hj] using hp
    · simpa only [hj] using ht.1
    · calc
        List.replicate xs.length 9 ++ (terminalExtra t c).toList =
            List.replicate xs.length 9 ++ e.toList := by rw [hj,ht.2.1]
        _ = List.replicate (xs.length + e.toList.length) 9 :=
          nines_append_extra xs.length e ht.2.2.2
        _ = List.replicate n 9 := by rw [← hlen]
    · simpa only [hj] using ht.2.2.1


theorem finished_nine_component {i j : Port} {xs : List Nat}
    (c e z : Option Nat) (hp : NineWalk i xs j)
    (ht : (c,e,z) ∈ finishRows j) :
    component i = component j ∧ component i < 6 := by
  have hc := nine_walk_component hp
  refine ⟨hc,?_⟩
  rw [hc]
  exact finish_component_checked j (c,e,z) ht

theorem original_nine_tail_realization (b : Nat) (hb : b ≤ 1)
    (front cap xs : List Nat) (s t : State) (n : Nat) (c z : Option Nat)
    (hcap : cap ≠ []) (hp : PairPath (initial b) front cap s)
    (ht : FinishedNineSuffix s xs n t c z) :
    Ready (⟨front ++ xs,c⟩ : Word) ∧
      stepWord (⟨front ++ xs,c⟩ : Word) =
        ⟨cap ++ List.replicate n 9,z⟩ := by
  have hs := nonempty_original_prefix_port b hb front cap s hp hcap
  rcases (finished_nines_iff s xs n t c z hs).mpr ht with
    ⟨ys,hpath,hterm,heq,hcenter⟩
  have hw := pairPath_semantics b hb (front ++ xs) (cap ++ ys) t c
    (path_append hp hpath) hterm
  refine ⟨hw.1,?_⟩
  simpa only [List.append_assoc,heq,hcenter] using hw.2

#print axioms pair_path_nines_iff
#print axioms nonempty_original_prefix_port
#print axioms nine_walk_component
#print axioms component_connected_iff
#print axioms every_port_recurrent
#print axioms nine_finish_iff
#print axioms finished_nines_iff
#print axioms finished_nine_component
#print axioms original_nine_tail_realization
end P196.OriginalCountObserver.NineOutputPortGrammar
