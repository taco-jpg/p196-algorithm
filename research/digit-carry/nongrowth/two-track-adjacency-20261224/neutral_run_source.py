"""Generate the literal witness table from the preserved finite result."""
import json
from pathlib import Path
root=Path(__file__).resolve().parent
data=json.loads((root/'neutral_run_flanks.json').read_text())
p=root/'draft/P196/Actual196NongrowthAdjacency/NineRuns.lean'
p.parent.mkdir(parents=True,exist_ok=True)
header='''import P196.Actual196NongrowthAdjacency.Basic

/-!
The unchanged two-layer carry relation at coefficient nine is idempotent.
Consequently every positive nine run contracts with its actual endpoint
states. The flank table describes this finite relaxation exactly; it is not
an assertion of physical realization or arbitrary-word sufficiency.
-/
namespace P196.Actual196NongrowthAdjacency
open P196.Agent9.InverseFibers
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Exact relation, stated without any new transition assumptions. -/
theorem nine_edge_description : ∀ p q : ProductState,
    edgeB 9 p q = true ↔
      (p.val,q.val) ∈ [(3,3),(3,7),(5,5),(6,6),(9,9),
        (10,10),(11,3),(11,7),(13,13),(14,14)] := by decide

theorem nine_edge_transitive : ∀ p q r : ProductState,
    edgeB 9 p q = true → edgeB 9 q r = true → edgeB 9 p r = true := by
  decide

/-- Exact finite-relation equality; this does not construct physical words. -/
theorem nine_edge_idempotent : ∀ p q : ProductState,
    (∃ r : ProductState, edgeB 9 p r = true ∧ edgeB 9 r q = true) ↔
      edgeB 9 p q = true := by decide

/-- The SAME endpoint states survive contraction of every positive run. -/
theorem nine_chain_contract (v : Nat → ProductState) (n : Nat) :
    0 < n → (∀ i, i < n → edgeB 9 (v i) (v (i+1)) = true) →
      edgeB 9 (v 0) (v n) = true := by
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn hs
    by_cases hz : n = 0
    · subst n
      exact hs 0 (by omega)
    · exact nine_edge_transitive (v 0) (v n) (v (n+1))
        (ih (by omega) (fun i hi => hs i (by omega))) (hs n (by omega))

def nineFollowers : Nat → List Nat
  | 0 | 1 => [9,14,15,16,17]
  | 4 | 5 | 6 => [9,10,11,12,14,15,16,17]
  | 9 => [0,1,4,5,6,9,10,11,12,14,15,16,17]
  | 10 | 11 => [4,5,6,9,10,11,14,15,16]
  | 12 => [4,5,6,9]
  | 14 | 15 | 16 => [0,1,4,5,6,9,10,11,14,15,16]
  | 17 => [0,1,4,5,6,9]
  | _ => []

def NineFlanks (x y : Nat) : Prop := y ∈ nineFollowers x
instance (x y : Nat) : Decidable (NineFlanks x y) := by
  unfold NineFlanks
  infer_instance

/-- Coherent first/nine/last edges imply the literal flank table. -/
theorem edgeB_nine_flanks : ∀ p q : ProductState, ∀ x : Symbol,
    edgeB x p q = true → ∀ r : ProductState,
    edgeB 9 q r = true → ∀ s : ProductState, ∀ y : Symbol,
    edgeB y r s = true → NineFlanks x.val y.val := by
  decide

/-- Saved witnesses concern only the finite product relation. -/
def nineWitness (x y : Nat) : ProductState × ProductState × ProductState × ProductState :=
  match x,y with
'''
rows=[]
for item in data['witnesses']:
 a,b,c,d=item['states']
 rows.append(f"  | {item['x']},{item['y']} => ({a},{b},{c},{d})")
footer='''
  | _,_ => (0,0,0,0)

theorem nine_flanks_witness : ∀ x y : Symbol,
    NineFlanks x.val y.val →
      let (p,q,r,s) := nineWitness x.val y.val
      edgeB x p q = true ∧ edgeB 9 q r = true ∧ edgeB y r s = true := by
  decide

theorem nine_flanks_iff : ∀ x y : Symbol,
    NineFlanks x.val y.val ↔ ∃ p q r s : ProductState,
      edgeB x p q = true ∧ edgeB 9 q r = true ∧ edgeB y r s = true := by
  intro x y
  constructor
  · intro h
    obtain ⟨p,q,r,s⟩ := nineWitness x.val y.val
    exact ⟨p,q,r,s,nine_flanks_witness x y h⟩
  · rintro ⟨p,q,r,s,hx,h9,hy⟩
    exact edgeB_nine_flanks p q x hx r h9 s y hy

/-- Uniform positive-length consequence with shared endpoint states. -/
theorem nine_run_flanks (x y : Symbol) (p s : ProductState)
    (v : Nat → ProductState) (n : Nat) (hn : 0 < n)
    (hx : edgeB x p (v 0) = true)
    (h9 : ∀ i, i < n → edgeB 9 (v i) (v (i+1)) = true)
    (hy : edgeB y (v n) s = true) : NineFlanks x.val y.val :=
  edgeB_nine_flanks p (v 0) x hx (v n) (nine_chain_contract v n hn h9) s y hy

def nineFlankPairs : List (Nat × Nat) :=
  (List.range 19).flatMap (fun x =>
    ((List.range 19).filter (fun y => decide (NineFlanks x y))).map (fun y => (x,y)))
def pairwiseOnlyNinePairs : List (Nat × Nat) :=
  (List.range 19).flatMap (fun x =>
    ((List.range 19).filter (fun y => decide
      (Compatible x 9 ∧ Compatible 9 y ∧ ¬ NineFlanks x y))).map (fun y => (x,y)))

theorem nine_flank_pair_count : nineFlankPairs.length = 108 := by decide
theorem extra_nine_flank_exclusion_count : pairwiseOnlyNinePairs.length = 61 := by decide
theorem twelve_nines_zero_excluded : ¬ NineFlanks 12 0 := by decide
theorem twelve_nines_one_excluded : ¬ NineFlanks 12 1 := by decide
theorem seventeen_nines_zero_allowed : NineFlanks 17 0 := by decide

#print axioms nine_edge_description
#print axioms nine_edge_transitive
#print axioms nine_edge_idempotent
#print axioms nine_chain_contract
#print axioms edgeB_nine_flanks
#print axioms nine_flanks_witness
#print axioms nine_flanks_iff
#print axioms nine_run_flanks
#print axioms nine_flank_pair_count
#print axioms extra_nine_flank_exclusion_count
#print axioms twelve_nines_zero_excluded
#print axioms twelve_nines_one_excluded
#print axioms seventeen_nines_zero_allowed
end P196.Actual196NongrowthAdjacency
'''
assert not p.exists(),'Preserve original source.'
p.write_text(header+'\n'.join(rows)+footer)
print(p)
