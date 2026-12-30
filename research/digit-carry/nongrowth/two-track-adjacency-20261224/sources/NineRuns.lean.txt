import P196.Actual196NongrowthAdjacency.Basic

/-!
The unchanged two-layer carry relation at coefficient nine is idempotent.
Consequently every positive nine run contracts with its actual endpoint
states. The flank table describes this finite relaxation exactly; it is not
an assertion of physical realization or arbitrary-word sufficiency.
-/
namespace P196.Actual196NongrowthAdjacency
open P196.Agent9.InverseFibers
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Exact relation, stated without any new transition assumptions. -/
theorem nine_edge_description : ∀ p q : ProductState,
    edgeB 9 p q = true ↔
      (p.val,q.val) ∈ [(3,3),(3,7),(5,5),(6,6),(9,9),
        (10,10),(11,3),(11,7),(13,13),(14,14)] := by decide

#check nine_edge_description

theorem nine_edge_transitive : ∀ p q r : ProductState,
    edgeB 9 p q = true → edgeB 9 q r = true → edgeB 9 p r = true := by
  decide

#check nine_edge_transitive

/-- Exact finite-relation equality; this does not construct physical words. -/
private theorem nine_edge_factor : ∀ p q : ProductState,
    edgeB 9 p q = true →
      edgeB 9 p (if p = 11 then 3 else p) = true ∧
      edgeB 9 (if p = 11 then 3 else p) q = true := by decide

theorem nine_edge_idempotent : ∀ p q : ProductState,
    (∃ r : ProductState, edgeB 9 p r = true ∧ edgeB 9 r q = true) ↔
      edgeB 9 p q = true := by
  intro p q
  constructor
  · rintro ⟨r,hp,hq⟩
    exact nine_edge_transitive p r q hp hq
  · intro h
    exact ⟨if p = 11 then 3 else p, nine_edge_factor p q h⟩

#check nine_edge_idempotent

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

#check nine_chain_contract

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

private def FlanksFrom (p : ProductState) : Prop :=
  ∀ q : ProductState, ∀ x : Symbol, edgeB x p q = true →
    ∀ r : ProductState, edgeB 9 q r = true →
    ∀ s : ProductState, ∀ y : Symbol, edgeB y r s = true → NineFlanks x.val y.val
private theorem flank_from_0 : FlanksFrom 0 := by unfold FlanksFrom; decide
#check flank_from_0
private theorem flank_from_1 : FlanksFrom 1 := by unfold FlanksFrom; decide
#check flank_from_1
private theorem flank_from_2 : FlanksFrom 2 := by unfold FlanksFrom; decide
#check flank_from_2
private theorem flank_from_3 : FlanksFrom 3 := by unfold FlanksFrom; decide
#check flank_from_3
private theorem flank_from_4 : FlanksFrom 4 := by unfold FlanksFrom; decide
#check flank_from_4
private theorem flank_from_5 : FlanksFrom 5 := by unfold FlanksFrom; decide
#check flank_from_5
private theorem flank_from_6 : FlanksFrom 6 := by unfold FlanksFrom; decide
#check flank_from_6
private theorem flank_from_7 : FlanksFrom 7 := by unfold FlanksFrom; decide
#check flank_from_7
private theorem flank_from_8 : FlanksFrom 8 := by unfold FlanksFrom; decide
#check flank_from_8
private theorem flank_from_9 : FlanksFrom 9 := by unfold FlanksFrom; decide
#check flank_from_9
private theorem flank_from_10 : FlanksFrom 10 := by unfold FlanksFrom; decide
#check flank_from_10
private theorem flank_from_11 : FlanksFrom 11 := by unfold FlanksFrom; decide
#check flank_from_11
private theorem flank_from_12 : FlanksFrom 12 := by unfold FlanksFrom; decide
#check flank_from_12
private theorem flank_from_13 : FlanksFrom 13 := by unfold FlanksFrom; decide
#check flank_from_13
private theorem flank_from_14 : FlanksFrom 14 := by unfold FlanksFrom; decide
#check flank_from_14
private theorem flank_from_15 : FlanksFrom 15 := by unfold FlanksFrom; decide
#check flank_from_15

/-- Coherent first/nine/last edges imply the literal flank table. -/
theorem edgeB_nine_flanks : ∀ p q : ProductState, ∀ x : Symbol,
    edgeB x p q = true → ∀ r : ProductState,
    edgeB 9 q r = true → ∀ s : ProductState, ∀ y : Symbol,
    edgeB y r s = true → NineFlanks x.val y.val := by
  intro p
  have hp : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 4 ∨ p.val = 5 ∨ p.val = 6 ∨ p.val = 7 ∨ p.val = 8 ∨ p.val = 9 ∨ p.val = 10 ∨ p.val = 11 ∨ p.val = 12 ∨ p.val = 13 ∨ p.val = 14 ∨ p.val = 15 := by
    have h := p.isLt
    omega
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have he : p = 0 := Fin.ext h
    subst p
    exact flank_from_0
  · have he : p = 1 := Fin.ext h
    subst p
    exact flank_from_1
  · have he : p = 2 := Fin.ext h
    subst p
    exact flank_from_2
  · have he : p = 3 := Fin.ext h
    subst p
    exact flank_from_3
  · have he : p = 4 := Fin.ext h
    subst p
    exact flank_from_4
  · have he : p = 5 := Fin.ext h
    subst p
    exact flank_from_5
  · have he : p = 6 := Fin.ext h
    subst p
    exact flank_from_6
  · have he : p = 7 := Fin.ext h
    subst p
    exact flank_from_7
  · have he : p = 8 := Fin.ext h
    subst p
    exact flank_from_8
  · have he : p = 9 := Fin.ext h
    subst p
    exact flank_from_9
  · have he : p = 10 := Fin.ext h
    subst p
    exact flank_from_10
  · have he : p = 11 := Fin.ext h
    subst p
    exact flank_from_11
  · have he : p = 12 := Fin.ext h
    subst p
    exact flank_from_12
  · have he : p = 13 := Fin.ext h
    subst p
    exact flank_from_13
  · have he : p = 14 := Fin.ext h
    subst p
    exact flank_from_14
  · have he : p = 15 := Fin.ext h
    subst p
    exact flank_from_15

#check edgeB_nine_flanks

/-- Saved witnesses concern only the finite product relation. -/
def nineWitness (x y : Nat) : ProductState × ProductState × ProductState × ProductState :=
  match x,y with
  | 0,9 => (0,5,5,5)
  | 0,14 => (0,5,5,7)
  | 0,15 => (0,5,5,10)
  | 0,16 => (0,5,5,10)
  | 0,17 => (0,5,5,10)
  | 1,9 => (0,5,5,5)
  | 1,14 => (0,5,5,7)
  | 1,15 => (0,5,5,10)
  | 1,16 => (0,5,5,10)
  | 1,17 => (0,5,5,10)
  | 4,9 => (4,5,5,5)
  | 4,10 => (8,9,9,2)
  | 4,11 => (8,9,9,2)
  | 4,12 => (8,9,9,2)
  | 4,14 => (4,5,5,7)
  | 4,15 => (4,5,5,10)
  | 4,16 => (4,5,5,10)
  | 4,17 => (4,5,5,10)
  | 5,9 => (4,9,9,9)
  | 5,10 => (4,9,9,2)
  | 5,11 => (4,9,9,2)
  | 5,12 => (4,9,9,2)
  | 5,14 => (4,9,9,11)
  | 5,15 => (4,13,13,10)
  | 5,16 => (4,13,13,10)
  | 5,17 => (4,13,13,10)
  | 6,9 => (4,9,9,9)
  | 6,10 => (4,9,9,2)
  | 6,11 => (4,9,9,2)
  | 6,12 => (4,9,9,2)
  | 6,14 => (4,9,9,11)
  | 6,15 => (4,13,13,10)
  | 6,16 => (4,13,13,10)
  | 6,17 => (4,13,13,10)
  | 9,0 => (10,10,10,0)
  | 9,1 => (10,10,10,0)
  | 9,4 => (6,6,6,4)
  | 9,5 => (6,6,6,8)
  | 9,6 => (6,6,6,8)
  | 9,9 => (5,5,5,5)
  | 9,10 => (9,9,9,2)
  | 9,11 => (9,9,9,2)
  | 9,12 => (9,9,9,2)
  | 9,14 => (5,5,5,7)
  | 9,15 => (5,5,5,10)
  | 9,16 => (5,5,5,10)
  | 9,17 => (5,5,5,10)
  | 10,4 => (1,6,6,4)
  | 10,5 => (1,6,6,8)
  | 10,6 => (1,6,6,8)
  | 10,9 => (1,6,6,6)
  | 10,10 => (1,3,3,2)
  | 10,11 => (1,3,3,2)
  | 10,14 => (1,3,7,6)
  | 10,15 => (1,3,7,10)
  | 10,16 => (1,3,7,10)
  | 11,4 => (1,6,6,4)
  | 11,5 => (1,6,6,8)
  | 11,6 => (1,6,6,8)
  | 11,9 => (1,6,6,6)
  | 11,10 => (1,3,3,2)
  | 11,11 => (1,3,3,2)
  | 11,14 => (1,3,7,6)
  | 11,15 => (1,3,7,10)
  | 11,16 => (1,3,7,10)
  | 12,4 => (1,6,6,4)
  | 12,5 => (1,6,6,8)
  | 12,6 => (1,6,6,8)
  | 12,9 => (1,6,6,6)
  | 14,0 => (11,10,10,0)
  | 14,1 => (11,10,10,0)
  | 14,4 => (7,6,6,4)
  | 14,5 => (7,6,6,8)
  | 14,6 => (7,6,6,8)
  | 14,9 => (9,11,3,3)
  | 14,10 => (9,11,3,2)
  | 14,11 => (9,11,3,2)
  | 14,14 => (9,11,7,6)
  | 14,15 => (9,11,7,10)
  | 14,16 => (9,11,7,10)
  | 15,0 => (5,10,10,0)
  | 15,1 => (5,10,10,0)
  | 15,4 => (5,10,10,8)
  | 15,5 => (5,14,14,8)
  | 15,6 => (5,14,14,8)
  | 15,9 => (5,10,10,10)
  | 15,10 => (5,11,3,2)
  | 15,11 => (5,11,3,2)
  | 15,14 => (5,11,7,6)
  | 15,15 => (5,11,7,10)
  | 15,16 => (5,11,7,10)
  | 16,0 => (5,10,10,0)
  | 16,1 => (5,10,10,0)
  | 16,4 => (5,10,10,8)
  | 16,5 => (5,14,14,8)
  | 16,6 => (5,14,14,8)
  | 16,9 => (5,10,10,10)
  | 16,10 => (5,11,3,2)
  | 16,11 => (5,11,3,2)
  | 16,14 => (5,11,7,6)
  | 16,15 => (5,11,7,10)
  | 16,16 => (5,11,7,10)
  | 17,0 => (5,10,10,0)
  | 17,1 => (5,10,10,0)
  | 17,4 => (5,10,10,8)
  | 17,5 => (5,14,14,8)
  | 17,6 => (5,14,14,8)
  | 17,9 => (5,10,10,10)
  | _,_ => (0,0,0,0)

theorem nine_flanks_witness : ∀ x y : Symbol,
    NineFlanks x.val y.val →
      let (p,q,r,s) := nineWitness x.val y.val
      edgeB x p q = true ∧ edgeB 9 q r = true ∧ edgeB y r s = true := by
  decide

#check nine_flanks_witness

theorem nine_flanks_iff : ∀ x y : Symbol,
    NineFlanks x.val y.val ↔ ∃ p q r s : ProductState,
      edgeB x p q = true ∧ edgeB 9 q r = true ∧ edgeB y r s = true := by
  intro x y
  constructor
  · intro h
    have hw := nine_flanks_witness x y h
    cases heq : nineWitness x.val y.val with
    | mk p rest =>
      rcases rest with ⟨q,r,s⟩
      refine ⟨p,q,r,s,?_⟩
      simpa only [heq] using hw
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
