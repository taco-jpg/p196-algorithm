import P196.Actual196NongrowthAdjacency.Basic

/-!
Exactness certificates for the saved finite two-layer carry relation.
Witnesses are extracted from product.json, not from a new graph census.
Every witness and the complete 19*16*16 edge count are checked by Lean.
Existence here concerns finite local carries only, not whole physical words.
-/
namespace P196.Actual196NongrowthAdjacency
open P196.Agent9.InverseFibers
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Base-16 encodings of saved three-state witnesses, indexed by both labels. -/
def pairCodes : Array (Array Nat) := #[
  #[0,0,0,0,1344,2112,2112,2112,0,1360,528,528,528,0,1872,2640,2640,2640,0],
  #[0,0,0,0,1344,2112,2112,2112,0,1360,528,528,528,0,1872,2640,2640,2640,0],
  #[0,0,0,0,1344,2112,2112,2112,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[138,138,138,0,1350,2118,2118,2118,0,1364,664,664,664,0,1876,2644,2644,2644,0],
  #[132,132,132,0,2436,2244,2244,2244,0,2452,660,660,660,0,2964,2772,2772,2772,0],
  #[132,132,132,0,2436,2244,2244,2244,0,2452,660,660,660,0,2964,2772,2772,2772,0],
  #[132,132,132,0,2436,2244,2244,2244,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[170,170,0,0,1126,2150,2150,0,0,1365,665,665,665,0,1877,2645,2645,2645,0],
  #[33,33,0,0,1121,2145,2145,0,0,1633,561,561,0,0,1649,2673,2673,0,0],
  #[33,33,0,0,1121,2145,2145,0,0,1633,561,561,0,0,1649,2673,2673,0,0],
  #[33,33,0,0,1121,2145,2145,0,0,1633,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[171,171,0,0,1127,2151,2151,0,0,953,697,697,0,0,1653,2677,2677,0,0],
  #[165,165,0,0,2213,2277,2277,0,0,2725,693,693,0,0,2741,2805,2805,0,0],
  #[165,165,0,0,2213,2277,2277,0,0,2725,693,693,0,0,2741,2805,2805,0,0],
  #[165,165,0,0,2213,2277,2277,0,0,2725,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
]

/-- One saved three-state witness for each compatible coefficient pair. -/
def pairWitness (x y : Nat) : ProductState × ProductState × ProductState :=
  let n := (pairCodes.getD x #[]).getD y 0
  (⟨n % 16, Nat.mod_lt _ (by decide)⟩,
   ⟨n / 16 % 16, Nat.mod_lt _ (by decide)⟩,
   ⟨n / 256 % 16, Nat.mod_lt _ (by decide)⟩)

#check pairWitness
private def PairWitnessRow (x : Symbol) : Prop := ∀ y : Symbol,
    Compatible x.val y.val →
      edgeB x (pairWitness x.val y.val).1 (pairWitness x.val y.val).2.1 = true ∧
      edgeB y (pairWitness x.val y.val).2.1 (pairWitness x.val y.val).2.2 = true

private theorem pair_witness_row_0 : PairWitnessRow 0 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_0

private theorem pair_witness_row_1 : PairWitnessRow 1 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_1

private theorem pair_witness_row_2 : PairWitnessRow 2 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_2

private theorem pair_witness_row_3 : PairWitnessRow 3 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_3

private theorem pair_witness_row_4 : PairWitnessRow 4 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_4

private theorem pair_witness_row_5 : PairWitnessRow 5 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_5

private theorem pair_witness_row_6 : PairWitnessRow 6 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_6

private theorem pair_witness_row_7 : PairWitnessRow 7 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_7

private theorem pair_witness_row_8 : PairWitnessRow 8 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_8

private theorem pair_witness_row_9 : PairWitnessRow 9 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_9

private theorem pair_witness_row_10 : PairWitnessRow 10 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_10

private theorem pair_witness_row_11 : PairWitnessRow 11 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_11

private theorem pair_witness_row_12 : PairWitnessRow 12 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_12

private theorem pair_witness_row_13 : PairWitnessRow 13 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_13

private theorem pair_witness_row_14 : PairWitnessRow 14 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_14

private theorem pair_witness_row_15 : PairWitnessRow 15 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_15

private theorem pair_witness_row_16 : PairWitnessRow 16 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_16

private theorem pair_witness_row_17 : PairWitnessRow 17 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_17

private theorem pair_witness_row_18 : PairWitnessRow 18 := by
  unfold PairWitnessRow
  decide
#check pair_witness_row_18

/-- Every listed pair has two edges with literally the same middle state. -/
theorem pair_witness_correct : ∀ x y : Symbol, Compatible x.val y.val →
    edgeB x (pairWitness x.val y.val).1 (pairWitness x.val y.val).2.1 = true ∧
    edgeB y (pairWitness x.val y.val).2.1 (pairWitness x.val y.val).2.2 = true := by
  intro x

  have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 ∨ x.val = 9 ∨ x.val = 10 ∨ x.val = 11 ∨ x.val = 12 ∨ x.val = 13 ∨ x.val = 14 ∨ x.val = 15 ∨ x.val = 16 ∨ x.val = 17 ∨ x.val = 18 := by
    have h := x.isLt
    omega

  rcases hx with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h

  · have he : x = 0 := Fin.ext h
    subst x
    exact pair_witness_row_0

  · have he : x = 1 := Fin.ext h
    subst x
    exact pair_witness_row_1

  · have he : x = 2 := Fin.ext h
    subst x
    exact pair_witness_row_2

  · have he : x = 3 := Fin.ext h
    subst x
    exact pair_witness_row_3

  · have he : x = 4 := Fin.ext h
    subst x
    exact pair_witness_row_4

  · have he : x = 5 := Fin.ext h
    subst x
    exact pair_witness_row_5

  · have he : x = 6 := Fin.ext h
    subst x
    exact pair_witness_row_6

  · have he : x = 7 := Fin.ext h
    subst x
    exact pair_witness_row_7

  · have he : x = 8 := Fin.ext h
    subst x
    exact pair_witness_row_8

  · have he : x = 9 := Fin.ext h
    subst x
    exact pair_witness_row_9

  · have he : x = 10 := Fin.ext h
    subst x
    exact pair_witness_row_10

  · have he : x = 11 := Fin.ext h
    subst x
    exact pair_witness_row_11

  · have he : x = 12 := Fin.ext h
    subst x
    exact pair_witness_row_12

  · have he : x = 13 := Fin.ext h
    subst x
    exact pair_witness_row_13

  · have he : x = 14 := Fin.ext h
    subst x
    exact pair_witness_row_14

  · have he : x = 15 := Fin.ext h
    subst x
    exact pair_witness_row_15

  · have he : x = 16 := Fin.ext h
    subst x
    exact pair_witness_row_16

  · have he : x = 17 := Fin.ext h
    subst x
    exact pair_witness_row_17

  · have he : x = 18 := Fin.ext h
    subst x
    exact pair_witness_row_18

/-- Exact two-edge realizability in the finite product relation. -/
theorem compatible_iff_two_edges (x y : Symbol) :
    Compatible x.val y.val ↔ ∃ p q r : ProductState,
      edgeB x p q = true ∧ edgeB y q r = true := by
  constructor
  · intro h
    exact ⟨(pairWitness x.val y.val).1, (pairWitness x.val y.val).2.1,
      (pairWitness x.val y.val).2.2, pair_witness_correct x y h⟩
  · rintro ⟨p,q,r,hx,hy⟩
    exact edgeB_adjacent p q x hx r y hy

/-- Every potential label/start/end triple is inspected once. -/
def productEdges : List (Symbol × ProductState × ProductState) :=
  (List.finRange 19).flatMap (fun x =>
    (List.finRange 16).flatMap (fun p =>
      ((List.finRange 16).filter (fun q => edgeB x p q)).map (fun q => (x,p,q))))

theorem product_edge_count : productEdges.length = 166 := by decide

theorem pack_first_second (p : ProductState) : pack (first p) (second p) = p := by
  apply Fin.ext
  change p.val % 4 + 4 * (p.val / 4) = p.val
  omega

private theorem local_output_lt (x : Nat) (p q : State) : output x p q < 19 := by
  unfold output
  have h0 := Nat.mod_lt (x + low p) (by decide : 0 < 10)
  have h1 := Nat.mod_lt (x + high q) (by decide : 0 < 10)
  omega

/-- The finite Boolean edge is exactly two original Local transitions. -/
theorem edgeB_iff_original_local (x : Symbol) (p q : ProductState) :
    edgeB x p q = true ↔ ∃ y z : Symbol,
      Local y (first p) (first q) x.val ∧
      Local z (second p) (second q) y.val ∧ z.val ≤ 9 := by
  constructor
  · intro h
    let y : Symbol := ⟨output x.val (first p) (first q), local_output_lt _ _ _⟩
    let z : Symbol := ⟨output y.val (second p) (second q), local_output_lt _ _ _⟩
    simp only [edgeB, decide_eq_true_eq] at h
    exact ⟨y,z,⟨x.isLt,h.1,h.2.1,rfl⟩,
      ⟨y.isLt,h.2.2.1,h.2.2.2.1,rfl⟩,h.2.2.2.2⟩
  · rintro ⟨y,z,hy,hz,hs⟩
    simpa only [pack_first_second] using
      edgeB_of_local x y z (first p) (first q) (second p) (second q) hy hz hs

/-- Sharp local-carry pair table; no boundary or whole-word realization claim. -/
theorem compatible_iff_original_adjacent (x w : Symbol) :
    Compatible x.val w.val ↔
      ∃ s t u v : Symbol, ∃ p0 p1 p2 q0 q1 q2 : State,
        Local s p0 p1 x.val ∧ Local t q0 q1 s.val ∧ t.val ≤ 9 ∧
        Local u p1 p2 w.val ∧ Local v q1 q2 u.val ∧ v.val ≤ 9 := by
  constructor
  · intro h
    rcases (compatible_iff_two_edges x w).1 h with ⟨p,q,r,hx,hw⟩
    rcases (edgeB_iff_original_local x p q).1 hx with ⟨s,t,hs,ht,hsmallt⟩
    rcases (edgeB_iff_original_local w q r).1 hw with ⟨u,v,hu,hv,hsmallv⟩
    exact ⟨s,t,u,v,first p,first q,first r,second p,second q,second r,
      hs,ht,hsmallt,hu,hv,hsmallv⟩
  · rintro ⟨s,t,u,v,p0,p1,p2,q0,q1,q2,hs,ht,hsmallt,hu,hv,hsmallv⟩
    exact adjacent_local_compatible hs ht hsmallt hu hv hsmallv

#print axioms pair_witness_correct
#print axioms compatible_iff_two_edges
#print axioms product_edge_count
#print axioms edgeB_iff_original_local
#print axioms compatible_iff_original_adjacent
end P196.Actual196NongrowthAdjacency
