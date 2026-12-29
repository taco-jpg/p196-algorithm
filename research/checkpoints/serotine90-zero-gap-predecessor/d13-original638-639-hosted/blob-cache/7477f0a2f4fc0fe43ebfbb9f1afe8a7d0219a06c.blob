import P196.UniformSixRelaxationProbe.StationaryTripleProjection
import Init.Data.List.Range
import Init.Data.Array.Lemmas

/-! Exact arithmetic interface for the saved full stationary graph.
Mixed-radix identifiers retain the original phase and low quotient.
Stored validity is separate from adjacency, because valid dead ends occur. -/
namespace UniformSixRelaxationProbe.StationaryGraphCertificate
open StationaryTripleCycle StationaryTripleProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev RowData := Option (Nat × List Nat)
def Bounded (s : Vertex) : Prop := s.w≤18 ∧ s.z≤18 ∧ s.x≤18 ∧ s.b≤1
def encode (p : Phase) (s : Vertex) : Nat :=
  p.val*13718+(((s.w*19+s.z)*19+s.x)*2+s.b)
def phaseOf (n : Nat) : Phase := ⟨(n/13718)%6,Nat.mod_lt _ (by decide)⟩
def vertexOf (n : Nat) : Vertex :=
  ⟨(n/722)%19,(n/38)%19,(n/2)%19,n%2⟩
theorem valid_bounded (p : Phase) (s : Vertex) (h : ValidNode p s) : Bounded s :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
theorem encode_lt (p : Phase) (s : Vertex) (h : Bounded s) : encode p s<82308 := by
  have hp := p.isLt
  rcases h with ⟨hw,hz,hx,hb⟩
  unfold encode
  omega
theorem phaseOf_encode (p : Phase) (s : Vertex) (h : Bounded s) :
    phaseOf (encode p s)=p := by
  apply Fin.eq_of_val_eq
  have hp := p.isLt
  rcases h with ⟨hw,hz,hx,hb⟩
  dsimp only [phaseOf,encode]
  omega
theorem vertexOf_encode (p : Phase) (s : Vertex) (h : Bounded s) :
    vertexOf (encode p s)=s := by
  rcases s with ⟨w,z,x,b⟩
  rcases h with ⟨hw,hz,hx,hb⟩
  change w≤18 at hw
  change z≤18 at hz
  change x≤18 at hx
  change b≤1 at hb
  unfold vertexOf encode
  simp only [Vertex.mk.injEq]
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega
theorem vertexOf_bounded (n : Nat) : Bounded (vertexOf n) := by
  dsimp [Bounded,vertexOf]
  omega
theorem encode_decode (n : Nat) (hn : n<82308) :
    encode (phaseOf n) (vertexOf n)=n := by
  dsimp [encode,phaseOf,vertexOf]
  omega
theorem encode_injective (p : Phase) (s t : Vertex)
    (hs : Bounded s) (ht : Bounded t)
    (h : encode p s=encode p t) : s=t := by
  have hc := congrArg vertexOf h
  simpa only [vertexOf_encode p s hs,vertexOf_encode p t ht] using hc

def wChoices (p : Phase) (s : Vertex) : List Nat :=
  if p.val%2=0 then (List.range 10).map (fun d => (s.w+s.b)%10+d)
  else [oddW p s]
def candidates (p : Phase) (s : Vertex) : List Vertex :=
  (wChoices p s).flatMap fun w =>
    [⟨w,StationaryTripleProjection.nextZ p s,StationaryTripleProjection.nextX p s,0⟩,
     ⟨w,StationaryTripleProjection.nextZ p s,StationaryTripleProjection.nextX p s,1⟩]
def successors (p : Phase) (s : Vertex) : List Nat :=
  ((candidates p s).filter (fun t => decide (ValidNode (next p) t))).map
    (fun t => encode (next p) t)
def computedRow (n : Nat) : Option (List Nat) :=
  if ValidNode (phaseOf n) (vertexOf n)
  then some (successors (phaseOf n) (vertexOf n)) else none
def strip (r : RowData) : Option (List Nat) := r.map Prod.snd
def BlockCheck (block : Nat) (rows : Array RowData) : Prop :=
  rows.size=722 ∧ ∀ i : Fin 722,
    strip (rows.getD i.val none)=computedRow (block*722+i.val)
instance (block : Nat) (rows : Array RowData) : Decidable (BlockCheck block rows) := by
  unfold BlockCheck
  infer_instance

#print axioms encode_lt
#print axioms phaseOf_encode
#print axioms vertexOf_encode
#print axioms encode_decode
#print axioms encode_injective
end UniformSixRelaxationProbe.StationaryGraphCertificate
