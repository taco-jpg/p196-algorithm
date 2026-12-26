import P196.Automata.RootLanguages.RootFactorBasis.Masks

/-! Finite certificates for the reachable ordered subset-pair graph.
Every numeric table is checked against the actual19-state image operation. -/

namespace PaperRootFactorBasis

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def states : List (Nat×Nat) :=
  [(524287,524287),(2046,524287),(2046,2046),(524284,524287),(1026,2046),(524284,524284),(1026,1026),(524272,524287),(12,524284),(2,1026),(524272,524272),(12,12),(2,2),(524032,524287),(240,524272),(524032,524032),(240,240),(458752,524287),(65280,524032),(458752,458752),(65280,65280),(896,2046),(1150,2046),(896,896),(1150,1150),(507904,524284),(1024,1026),(16380,524284),(507904,507904),(1024,1024),(16380,16380),(992,2046),(1054,2046),(992,992),(1054,1054),(523264,524284),(1020,524284),(523264,523264),(1020,1020),(1022,2046),(1024,2046),(1022,1022)]

def state (i : Nat) : Nat×Nat := states.getD i (0,0)

def edges : List (Nat×Nat) :=
  [(0,2),(3,4),(5,6),(7,2),(8,9),(10,2),(11,12),(13,2),(14,42),(11,42),(15,2),(16,42),(11,42),(17,2),(18,42),(19,2),(20,42),(42,21),(19,22),(42,23),(19,24),(25,26),(27,9),(28,29),(30,12),(42,31),(42,12),(10,32),(42,33),(42,12),(10,34),(35,26),(36,9),(37,29),(38,12),(42,39),(10,40),(42,41),(10,29),(5,26),(42,9),(5,29)]

def next (b : Bool) (i : Nat) : Nat :=
  if b then (edges.getD i (42,42)).2 else (edges.getD i (42,42)).1

def ranks : List Nat := [0,11,0,10,10,0,0,9,9,1,0,0,0,8,8,0,0,7,7,0,0,6,6,0,0,5,1,5,0,0,0,4,4,0,0,3,3,0,0,2,2,0]

def rank (i : Nat) : Nat := ranks.getD i 0
def start (b : Bool) : Nat := if b then 1 else 0
def pairAfter (b : Bool) (q : Nat×Nat) : Nat×Nat := (after b q.1,after b q.2)
def kills (b : Bool) (i : Nat) : Bool :=
  decide (after b (state i).1=0 ∧ after b (state i).2≠0)

def coreIds : List Nat := (List.range 42).filter (fun i=>decide (0<rank i))
def killEdges : List (Nat×Bool) := (List.range 42).flatMap (fun i=>
  (if kills false i then [(i,false)] else [])++(if kills true i then [(i,true)] else []))

def witnesses : List (List Bool) :=
  [[false],[true],[false,true],[true,false],[true,true],[false,true,false],[false,true,true],[true,false,false],[true,true,false],[true,true,true],[false,true,false,false],[false,true,true,false],[false,true,true,true],[true,false,false,false],[true,true,false,false],[false,true,false,false,false],[false,true,true,false,false],[true,false,false,false,false],[true,true,false,false,false],[false,true,false,false,false,false],[false,true,true,false,false,false],[true,false,false,false,false,true],[true,true,false,false,false,true],[false,true,false,false,false,false,true],[false,true,true,false,false,false,true],[true,false,false,false,false,true,false],[true,false,false,false,false,true,true],[true,true,false,false,false,true,false],[false,true,false,false,false,false,true,false],[false,true,false,false,false,false,true,true],[false,true,true,false,false,false,true,false],[true,false,false,false,false,true,false,true],[true,true,false,false,false,true,false,true],[false,true,false,false,false,false,true,false,true],[false,true,true,false,false,false,true,false,true],[true,false,false,false,false,true,false,true,false],[true,true,false,false,false,true,false,true,false],[false,true,false,false,false,false,true,false,true,false],[false,true,true,false,false,false,true,false,true,false],[true,false,false,false,false,true,false,true,false,true],[true,true,false,false,false,true,false,true,false,true],[false,true,false,false,false,false,true,false,true,false,true]]

def witness (i : Nat) : List Bool := witnesses.getD i []

theorem state_certificate : ∀ i,i<42 →
    (state i).1≠0 ∧ (state i).1<2^19 ∧ (state i).2<2^19 := by decide +kernel

theorem initial_certificate : ∀ b : Bool,
    start b<42 ∧ state (start b)=(after b full,full) := by decide +kernel

theorem transition_certificate : ∀ i,i<42 → ∀ b : Bool,
    (next b i<42 ↔ after b (state i).1≠0) ∧
    (next b i<42 → state (next b i)=pairAfter b (state i)) ∧
    (next b i<42 ∨ next b i=42) := by decide +kernel

theorem rank_certificate : ∀ i,i<42 → rank i≤11 ∧
    (∀ b : Bool,kills b i=true → 0<rank i) ∧
    (∀ b : Bool,next b i<42 → 0<rank (next b i) → rank (next b i)<rank i) := by
  decide +kernel

theorem witness_certificate : ∀ i,i<42 → witness i≠[] ∧ wordState (witness i)≠0 ∧
    (wordState (witness i),wordState (witness i).tail)=state i := by decide +kernel

theorem graph_cardinalities : states.length=42 ∧ states.Nodup ∧
    coreIds.length=21 ∧ killEdges.length=8 := by decide +kernel

theorem exact_killing_edges : killEdges=
    [(8,true),(9,true),(14,true),(17,false),(25,false),(26,false),(35,false),(40,false)] := by
  decide +kernel

end PaperRootFactorBasis
