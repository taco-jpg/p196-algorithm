import P196.UniformSixRelaxationProbe.ThirteenSixEighteenExclusion

/-! Ten observed inlet bits suffice for the new eighteen-row word.
The other seven source-row inlets follow from the same coefficient word
and the accepted single-column Rules. No terminal inlet is constrained. -/
namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def SparseInlets (L : Nat → Nat → Nat) : Prop :=
  L 0 1=0 ∧ L 2 1=0 ∧ L 6 1=0 ∧ L 7 1=1 ∧ L 9 1=1 ∧
  L 10 1=0 ∧ L 12 1=1 ∧ L 13 1=0 ∧ L 15 1=0 ∧ L 16 1=1

private theorem odd_six_fourteen (l h : Nat) (_hl : l≤1) (_hh : h≤1)
    (_step : 14=(6+l)%10+(6+h)%10) : l=1 := by
  omega

private theorem odd_nine_zero (l h : Nat) (_hl : l≤1) (_hh : h≤1)
    (_step : 0=(9+l)%10+(9+h)%10) : l=1 := by
  omega

private theorem odd_zero_zero (l h : Nat) (_hl : l≤1) (_hh : h≤1)
    (_step : 0=(0+l)%10+(0+h)%10) : l=0 := by
  omega

private theorem odd_four_eight (l h : Nat) (_hl : l≤1) (_hh : h≤1)
    (_step : 8=(4+l)%10+(4+h)%10) : l=0 := by
  omega

private theorem even_zero_zero (l x : Nat) (_hl : l≤1)
    (_step : 0=(0+l)%10+x) : l=0 := by
  omega

private theorem even_fifteen_five (l x : Nat) (_hl : l≤1)
    (_step : 5=(15+l)%10+x) : l=0 := by
  omega

private theorem even_five_fifteen (l x : Nat) (_hl : l≤1) (_hx : x<10)
    (_step : 15=(5+l)%10+x) : l=1 := by
  omega

private theorem seven_inlets_forced (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) :
    L 1 1=1 ∧ L 3 1=1 ∧ L 4 1=0 ∧ L 5 1=0 ∧
    L 8 1=0 ∧ L 11 1=0 ∧ L 14 1=1 := by
  have v1 : A 1 1=6 := values ⟨1,by decide⟩
  have v2 : A 2 1=14 := values ⟨2,by decide⟩
  have v3 : A 3 1=9 := values ⟨3,by decide⟩
  have v4 : A 4 1=0 := values ⟨4,by decide⟩
  have v5 : A 5 1=0 := values ⟨5,by decide⟩
  have v6 : A 6 1=0 := values ⟨6,by decide⟩
  have v8 : A 8 1=15 := values ⟨8,by decide⟩
  have v9 : A 9 1=5 := values ⟨9,by decide⟩
  have v11 : A 11 1=4 := values ⟨11,by decide⟩
  have v12 : A 12 1=8 := values ⟨12,by decide⟩
  have v14 : A 14 1=5 := values ⟨14,by decide⟩
  have v15 : A 15 1=15 := values ⟨15,by decide⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply odd_six_fourteen (L 1 1) (H 1 0)
      (r.bounds 1 (by decide) 1).2.1 (r.bounds 1 (by decide) 0).2.2
    have step : A 2 1=(A 1 1+L 1 1)%10+(A 1 1+H 1 0)%10 :=
      r.odd 1 (by decide) (by decide) 1 (by decide) (by decide)
    rw [v1,v2] at step
    exact step
  · apply odd_nine_zero (L 3 1) (H 3 0)
      (r.bounds 3 (by decide) 1).2.1 (r.bounds 3 (by decide) 0).2.2
    have step : A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 0)%10 :=
      r.odd 3 (by decide) (by decide) 1 (by decide) (by decide)
    rw [v3,v4] at step
    exact step
  · apply even_zero_zero (L 4 1) ((A 4 2+H 4 1)%10)
      (r.bounds 4 (by decide) 1).2.1
    have step : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
      r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
    rw [v4,v5] at step
    exact step
  · apply odd_zero_zero (L 5 1) (H 5 0)
      (r.bounds 5 (by decide) 1).2.1 (r.bounds 5 (by decide) 0).2.2
    have step : A 6 1=(A 5 1+L 5 1)%10+(A 5 1+H 5 0)%10 :=
      r.odd 5 (by decide) (by decide) 1 (by decide) (by decide)
    rw [v5,v6] at step
    exact step
  · apply even_fifteen_five (L 8 1) ((A 8 2+H 8 1)%10)
      (r.bounds 8 (by decide) 1).2.1
    have step : A 9 1=(A 8 1+L 8 1)%10+(A 8 2+H 8 1)%10 :=
      r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
    rw [v8,v9] at step
    exact step
  · apply odd_four_eight (L 11 1) (H 11 0)
      (r.bounds 11 (by decide) 1).2.1 (r.bounds 11 (by decide) 0).2.2
    have step : A 12 1=(A 11 1+L 11 1)%10+(A 11 1+H 11 0)%10 :=
      r.odd 11 (by decide) (by decide) 1 (by decide) (by decide)
    rw [v11,v12] at step
    exact step
  · apply even_five_fifteen (L 14 1) ((A 14 2+H 14 1)%10)
      (r.bounds 14 (by decide) 1).2.1 (Nat.mod_lt _ (by decide))
    have step : A 15 1=(A 14 1+L 14 1)%10+(A 14 2+H 14 1)%10 :=
      r.even 14 (by decide) (by decide) 1 (by decide) (by decide)
    rw [v14,v15] at step
    exact step

/-- Recover every source-row inlet from the ten observed bits. -/
theorem inlets_of_sparse (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (sparse : SparseInlets L) :
    Inlets L := by
  rcases sparse with ⟨h0,h2,h6,h7,h9,h10,h12,h13,h15,h16⟩
  rcases seven_inlets_forced A L H r values with ⟨h1,h3,h4,h5,h8,h11,h14⟩
  intro i
  change L i.val 1=inletWord.getD i.val 0
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 := by omega
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi
  · simpa [hi,inletWord] using h0
  · simpa [hi,inletWord] using h1
  · simpa [hi,inletWord] using h2
  · simpa [hi,inletWord] using h3
  · simpa [hi,inletWord] using h4
  · simpa [hi,inletWord] using h5
  · simpa [hi,inletWord] using h6
  · simpa [hi,inletWord] using h7
  · simpa [hi,inletWord] using h8
  · simpa [hi,inletWord] using h9
  · simpa [hi,inletWord] using h10
  · simpa [hi,inletWord] using h11
  · simpa [hi,inletWord] using h12
  · simpa [hi,inletWord] using h13
  · simpa [hi,inletWord] using h14
  · simpa [hi,inletWord] using h15
  · simpa [hi,inletWord] using h16

/-- Apply the recorded-tree exclusion with only ten observed inlets. -/
theorem stencil_excluded_sparse (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (sparse : SparseInlets L) : False := by
  exact stencil_excluded A L H r values (inlets_of_sparse A L H r values sparse)

/-- The same-field collector retains the original full spatial margin. -/
theorem fields_excluded_sparse {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c)
    (values : Values (fun i d => Fields.column E (t+i) (c-d)))
    (sparse : SparseInlets (fun i d => Fields.inlet E (t+i) (c-d))) : False := by
  exact stencil_excluded_sparse _ _ _
    (EvenFourSixEighteenTurn.fields_rules E h t c ht hc heven ho) values sparse

/-- One fixed normalization is used for every coefficient and inlet. -/
theorem fields_normalized_excluded_sparse {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c)
    (values : Values
      (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d))))
    (sparse : SparseInlets
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))) : False := by
  exact stencil_excluded_sparse _ _ _
    (EvenFourSixEighteenTurn.fields_normalized_rules E h rotation t c ht hc heven ho)
    values sparse

#print axioms inlets_of_sparse
#print axioms stencil_excluded_sparse
#print axioms fields_excluded_sparse
#print axioms fields_normalized_excluded_sparse
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn
