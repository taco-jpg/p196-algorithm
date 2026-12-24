import P196.X07AdaptiveZeros.FrontTriplePotentialData

/-! Small Boolean rows for the same complete three-cell finite budget.
Every original state and both control bits remain quantified. The soundness
lemma connects each kernel-reduced Boolean row to the original proposition. -/
namespace X07AdaptiveZeros

def frontTripleCheckPoint (a p f t d u : Nat) : Bool :=
  let g := frontPairOuterCarry a d
  let v := frontTripleStep g p f t u
  decide (3*frontPairErosion g p f ((t+u)/10)+
    frontTripleWidthPotential (frontPairOuterNext a d) v.1 v.2.1 v.2.2≤
      frontTripleWidthPotential a p f t+7*g)

def frontTripleCheckRow (a p : Nat) : Bool :=
  (List.range 19).all (fun f =>
    (List.range 19).all (fun t =>
      ([0,1] : List Nat).all (fun d =>
        ([0,1] : List Nat).all (fun u => frontTripleCheckPoint a p f t d u))))

theorem front_triple_check_row_sound (a p : Nat)
    (h : frontTripleCheckRow a p=true) :
    ∀ f ∈ List.range 19, ∀ t ∈ List.range 19,
      ∀ d ∈ [0,1], ∀ u ∈ [0,1],
        let g := frontPairOuterCarry a d
        let v := frontTripleStep g p f t u
        3*frontPairErosion g p f ((t+u)/10)+
          frontTripleWidthPotential (frontPairOuterNext a d) v.1 v.2.1 v.2.2≤
            frontTripleWidthPotential a p f t+7*g := by
  intro f hf t ht d hd u hu
  unfold frontTripleCheckRow at h
  have h1 := List.all_eq_true.mp h f hf
  have h2 := List.all_eq_true.mp h1 t ht
  have h3 := List.all_eq_true.mp h2 d hd
  have h4 := List.all_eq_true.mp h3 u hu
  unfold frontTripleCheckPoint at h4
  exact of_decide_eq_true h4

#print axioms front_triple_check_row_sound
end X07AdaptiveZeros
