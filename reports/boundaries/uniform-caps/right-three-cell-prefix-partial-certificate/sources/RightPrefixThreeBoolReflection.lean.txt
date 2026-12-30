import P196.UniformCapGluing.RightPrefixThreeDivision

namespace N76RightPrefixThree.Table

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A direct Boolean presentation of the forward strict-rank obligation.
The guard is false for rank zero or an incoming-marked source. -/
private def rankGateB (s t : Nat) (incoming : Bool) : Bool :=
  if 0 < s then
    if incoming then true else decide (0 < t) && decide (t < s)
  else true

private theorem rankGateB_eq_true_iff (s t : Nat) (incoming : Bool) :
    rankGateB s t incoming = true ↔
      (0 < s → incoming = false → 0 < t ∧ t < s) := by
  cases incoming <;> by_cases hs : 0 < s <;> simp [rankGateB, hs]

/-- The same two directed rank tests, with each packed entry named once. -/
def divKindEdgeB (k : Kind) (a b q x y z : Nat) : Bool :=
  let sc := divCode k.source a b q
  let tc := divCode k.target x y z
  rankGateB (sc / 2) (tc / 2) (decide (sc % 2 = 1)) &&
    rankGateB (tc / 2) (sc / 2) (!(decide (tc % 2 = 1)))

theorem divKindEdgeB_eq_true_iff (k : Kind) (a b q x y z : Nat) :
    divKindEdgeB k a b q x y z = true ↔ DivKindEdge k a b q x y z := by
  simp only [divKindEdgeB, DivKindEdge, Bool.and_eq_true,
    rankGateB_eq_true_iff, divRank, divIncoming, Bool.not_eq_false'] <;> rfl

/-- ArithmeticStep3, including its none branch, is reused unchanged. -/
def divKindStepB (k : Kind) (a b q e beta : Nat) : Bool :=
  match arithmeticStep3 k.high k.moving k.value a b q e beta with
  | none => true
  | some (x, y, z) => divKindEdgeB k a b q x y z

theorem divKindStepB_eq_true_iff (k : Kind) (a b q e beta : Nat) :
    divKindStepB k a b q e beta = true ↔ DivKindStep k a b q e beta := by
  unfold divKindStepB DivKindStep
  split <;> simp_all [divKindEdgeB_eq_true_iff]

/-- Standard List.all reflection over the complete initial interval. -/
private theorem allRange_eq_true_iff (n : Nat) (f : Nat → Bool) :
    (List.range n).all f = true ↔ ∀ i : Fin n, f i.val = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact h i.val (List.mem_range.mpr i.isLt)
  · intro h i hi
    exact h ⟨i, List.mem_range.mp hi⟩

/-- The actual fourth-cell and suffix-carry ports for one source triple. -/
def divKindPortsB (k : Kind) (a b q : Nat) : Bool :=
  (List.range (if k.moving then 19 else 1)).all fun e =>
    (List.range 2).all fun beta => divKindStepB k a b q e beta

theorem divKindPortsB_eq_true_iff (k : Kind) (a b q : Nat) :
    divKindPortsB k a b q = true ↔
      ∀ (e : Fin (if k.moving then 19 else 1)) (beta : Fin 2),
        DivKindStep k a b q e beta := by
  simp only [divKindPortsB, allRange_eq_true_iff, divKindStepB_eq_true_iff]

/-- Optional fixed-q Boolean certificate interface; no q is certified here. -/
def divKindQCheckedB (k : Kind) (q : Nat) : Bool :=
  (List.range 19).all fun a =>
    (List.range 19).all fun b => divKindPortsB k a b q

theorem divKindQCheckedB_eq_true_iff (k : Kind) (q : Nat) :
    divKindQCheckedB k q = true ↔
      ∀ (a b : Fin 19) (e : Fin (if k.moving then 19 else 1)) (beta : Fin 2),
        DivKindStep k a b q e beta := by
  simp only [divKindQCheckedB, allRange_eq_true_iff, divKindPortsB_eq_true_iff]

/-- Complete Boolean reflection of the unchanged DivKindChecked predicate.
The enumeration retains the original a,b,q,e,beta order and every port. -/
def divKindCheckedB (k : Kind) : Bool :=
  (List.range 19).all fun a =>
    (List.range 19).all fun b =>
      (List.range 19).all fun q => divKindPortsB k a b q

theorem divKindCheckedB_eq_true_iff (k : Kind) :
    divKindCheckedB k = true ↔ DivKindChecked k := by
  simp only [divKindCheckedB, allRange_eq_true_iff,
    divKindPortsB_eq_true_iff, DivKindChecked]

theorem kindQChecked_of_bool (k : Kind) (q : Nat)
    (h : divKindQCheckedB k q = true) :
    ∀ (a b : Fin 19) (e : Fin (if k.moving then 19 else 1)) (beta : Fin 2),
      KindStep k a b q e beta := by
  intro a b e beta
  exact (kindStep_iff_div k a b q e beta).mpr
    ((divKindQCheckedB_eq_true_iff k q).mp h a b e beta)

theorem kindChecked_of_bool (k : Kind) (h : divKindCheckedB k = true) :
    KindChecked k :=
  kindChecked_of_div k ((divKindCheckedB_eq_true_iff k).mp h)

#print axioms divKindEdgeB_eq_true_iff
#print axioms divKindStepB_eq_true_iff
#print axioms divKindPortsB_eq_true_iff
#print axioms divKindQCheckedB_eq_true_iff
#print axioms divKindCheckedB_eq_true_iff
#print axioms kindQChecked_of_bool
#print axioms kindChecked_of_bool

end N76RightPrefixThree.Table
