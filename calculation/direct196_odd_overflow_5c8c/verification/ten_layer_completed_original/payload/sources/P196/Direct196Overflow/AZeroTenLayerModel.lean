import P196.Direct196Overflow.AZeroFiveLayerStrip

/-!
A finite-column interface for ten ORIGINAL Agent107 transducers.
The saved certificate supplies finite state sets; this module supplies
only the semantic completeness of one column. No centre, ordinary-orbit,
or reachability assertion is introduced.
-/
namespace Direct196Overflow.AZeroTenLayerStrip
open Agent107.FoldedTransducer (Transition emit initial nextState)
open N152CarrySeparation.NeutralRunInverse (Route canHold tile tick)
open X07AdaptiveZeros.RegularInverseLanguage (interval)
set_option autoImplicit false
set_option Elab.async false

abbrev FState := Agent107.FoldedTransducer.State

structure Node where
  ports : List FState
  route : Nat
  deriving DecidableEq

structure Spec where
  fixed : List (Option Nat)
  routeActive : Bool
  deriving DecidableEq

def Excluded (m b : Nat) : Prop :=
  (m = 4 ∧ b = 0) ∨ (m = 4 ∧ b = 11) ∨
  (m = 6 ∧ b = 11) ∨ (m = 7 ∧ b = 0) ∨ (m = 7 ∧ b = 11)

instance (m b : Nat) : Decidable (Excluded m b) := by
  unfold Excluded
  infer_instance

def hPrefix (m b : Nat) : List Nat :=
  [16] ++ List.replicate (m+2) 9 ++ [if b = 0 then 16 else 11]

def gPrefix (m b : Nat) : List Nat :=
  [7,7] ++ List.replicate (m+1) 0 ++
    (if b = 0 then [7,7] else [2,9])

def fPrefix (m b : Nat) : List Nat :=
  [14,14] ++ List.replicate (m+1) 0 ++
    (if b = 0 then [14,14] else [5,9])

def ePrefix (m b : Nat) : List Nat :=
  [5,10,5] ++ List.replicate m 0 ++ [5,if b = 0 then 10 else 15]

def dPrefix (m b : Nat) : List Nat :=
  [11,0,11] ++ List.replicate m 0 ++ [11,b]

def prefixes (m b : Nat) : List (List Nat) :=
  [[9,9,11],[10,9,1],[1,0,11,3],[2,1,2,7],[4,2,4,14],[8,4,9,9],
    hPrefix m b,gPrefix m b,fPrefix m b,ePrefix m b,dPrefix m b]

def prefixSlot (p : List Nat) (i : Nat) : Option Nat :=
  if i < p.length then some (p.getD i 0) else none

def columnSpec (m b i : Nat) : Spec :=
  ⟨(prefixes m b).map (fun p => prefixSlot p i),
    decide (2 ≤ i ∧ i < m+3)⟩

def Allows (slot : Option Nat) (a : Nat) : Prop :=
  match slot with
  | none => True
  | some v => a = v

instance (slot : Option Nat) (a : Nat) : Decidable (Allows slot a) := by
  cases slot <;> unfold Allows <;> infer_instance

/-- The final row is binary in the original paired-column sense. -/
def Binary (a : Nat) : Prop := a = 0 ∨ a = 11

instance (a : Nat) : Decidable (Binary a) := by
  unfold Binary
  infer_instance

/-- A column of coherent original transitions. Every emitted coefficient
is literally the next row's input; the terminal coefficient is binary. -/
inductive RawColumn :
    List (Option Nat) → List FState → List FState → List Nat → Prop where
  | nil (slot : Option Nat) (a : Nat)
      (hp : Allows slot a) (hb : Binary a) :
      RawColumn [slot] [] [] [a]
  | cons {slot : Option Nat} {slots : List (Option Nat)}
      {s t : FState} {ss ts : List FState} {a y : Nat} {ys : List Nat}
      (hp : Allows slot a) (ht : Transition s a t)
      (he : emit s a t.high = y)
      (hr : RawColumn slots ss ts (y :: ys)) :
      RawColumn (slot :: slots) (s :: ss) (t :: ts) (a :: y :: ys)

/-- Prefix restrictions are applied before each original one-cell step.
The only enumerated port is the original binary next-high port. -/
def advance : List FState → List (Option Nat) → Nat →
    List (List FState × List Nat)
  | [], [slot], a =>
      if Allows slot a ∧ Binary a then [([], [a])] else []
  | [], _, _ => []
  | s :: ss, slot :: slots, a =>
      if Allows slot a then
        (AZeroFiveLayerStrip.one s a).flatMap fun entry =>
          (advance ss slots entry.2).map fun tail =>
            (entry.1 :: tail.1, a :: tail.2)
      else []
  | _ :: _, [], _ => []

/-- The active branch uses exactly the existing neutral Route choices.
Outside the retained interval the Route state is unchanged. -/
def routeChoices (active : Bool) (rho a : Nat) : List Nat :=
  if active then AZeroFiveLayerStrip.routeNext 2 rho a else [rho]

def nexts (spec : Spec) (s : Node) : List Node :=
  (List.range 19).flatMap fun a =>
    (advance s.ports spec.fixed a).flatMap fun c =>
      (routeChoices spec.routeActive s.route (c.2.getD 5 0)).map
        (fun rho => ⟨c.1,rho⟩)

def initialNode : Node :=
  ⟨[initial 1,initial 1,initial 0,initial 0,initial 0,
     initial 0,initial 1,initial 0,initial 1,initial 0],1⟩

private theorem one_complete (s t : FState) (a : Nat)
    (ht : Transition s a t) :
    (t,emit s a t.high) ∈ AZeroFiveLayerStrip.one s a := by
  unfold AZeroFiveLayerStrip.one
  apply List.mem_flatMap.mpr
  refine ⟨t.high,List.mem_range.mpr (by have h := ht.2.2.1; omega),?_⟩
  have heq : nextState s a t.high = t := ht.2.2.2.2.symm
  simp only [heq,if_pos ht,List.mem_singleton]

private theorem advance_complete {slots : List (Option Nat)}
    {ss ts : List FState} {xs : List Nat}
    (h : RawColumn slots ss ts xs) :
    (ts,xs) ∈ advance ss slots (xs.headD 0) := by
  induction h with
  | nil slot a hp hb =>
      change ([],[a]) ∈ advance [] [slot] a
      simp only [advance,if_pos (And.intro hp hb),List.mem_singleton]
  | @cons slot slots s t ss ts a y ys hp ht he hr ih =>
      change (t :: ts,a :: y :: ys) ∈ advance (s :: ss) (slot :: slots) a
      rw [advance,if_pos hp]
      apply List.mem_flatMap.mpr
      have hm : (t,y) ∈ AZeroFiveLayerStrip.one s a := by
        simpa only [he] using one_complete s t a ht
      refine ⟨(t,y),hm,?_⟩
      change (ts,y :: ys) ∈ advance ss slots y at ih
      exact List.mem_map.mpr ⟨(ts,y :: ys),ih,rfl⟩

/-- Completeness of the finite column interface for original transition
paths. No relation between independently chosen rows is substituted. -/
theorem column_next_complete (spec : Spec) (s t : Node)
    (a : Nat) (xs : List Nat) (ha : a ≤ 18)
    (h : RawColumn spec.fixed s.ports t.ports (a :: xs))
    (hr : t.route ∈ routeChoices spec.routeActive s.route
      ((a :: xs).getD 5 0)) : t ∈ nexts spec s := by
  unfold nexts
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  have hc : (t.ports,a :: xs) ∈ advance s.ports spec.fixed a :=
    advance_complete h
  refine ⟨(t.ports,a :: xs),hc,?_⟩
  exact List.mem_map.mpr ⟨t.route,hr,by cases t; rfl⟩

/-- Public reuse of the already proved original column coupling. -/
theorem raw_column_advance_complete {slots : List (Option Nat)}
    {ss ts : List FState} {xs : List Nat}
    (h : RawColumn slots ss ts xs) :
    (ts,xs) ∈ advance ss slots (xs.headD 0) :=
  advance_complete h

#print axioms raw_column_advance_complete

#print axioms column_next_complete
end Direct196Overflow.AZeroTenLayerStrip
