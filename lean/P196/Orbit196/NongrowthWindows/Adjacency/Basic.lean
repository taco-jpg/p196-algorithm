import P196.Dynamics.Predecessors.ProtectedOverflow.TwoHistories.InverseFibers

/-!
Two original no-overflow Local tracks, with the final coefficient at most nine.
Adjacent columns share BOTH original carry states. The conclusion is a
necessary adjacent-column condition, not complete-history sufficiency.
-/
namespace P196.Actual196NongrowthAdjacency

open P196.Agent9.InverseFibers

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

abbrev ProductState := Fin 16
def first (p : ProductState) : State := ⟨p.val % 4, Nat.mod_lt _ (by decide)⟩
def second (p : ProductState) : State := ⟨p.val / 4, by have := p.isLt; omega⟩
def pack (a b : State) : ProductState :=
  ⟨a.val + 4 * b.val, by have := a.isLt; have := b.isLt; omega⟩

@[simp] theorem first_pack (a b : State) : first (pack a b) = a := by
  apply Fin.ext
  change (a.val + 4 * b.val) % 4 = a.val
  have := a.isLt
  omega

@[simp] theorem second_pack (a b : State) : second (pack a b) = b := by
  apply Fin.ext
  change (a.val + 4 * b.val) / 4 = b.val
  have := a.isLt
  omega

def output (x : Nat) (p q : State) : Nat :=
  (x + low p) % 10 + (x + high q) % 10

/-- Original quotient guards, with outputs fixed by original remainders. -/
def edgeB (x : Symbol) (p q : ProductState) : Bool :=
  let y := output x.val (first p) (first q)
  let z := output y (second p) (second q)
  decide ((x.val + low (first p)) / 10 = low (first q) ∧
    (x.val + high (first q)) / 10 = high (first p) ∧
    (y + low (second p)) / 10 = low (second q) ∧
    (y + high (second q)) / 10 = high (second p) ∧ z ≤ 9)

theorem edgeB_of_local (x y z : Symbol) (p0 p1 q0 q1 : State)
    (hx : Local y p0 p1 x.val) (hy : Local z q0 q1 y.val)
    (hz : z.val ≤ 9) : edgeB x (pack p0 q0) (pack p1 q1) = true := by
  have hxy : output x.val p0 p1 = y.val := hx.2.2.2
  have hyz : output y.val q0 q1 = z.val := hy.2.2.2
  simp only [edgeB, first_pack, second_pack, hxy, hyz, decide_eq_true_eq]
  exact ⟨hx.2.1, hx.2.2.1, hy.2.1, hy.2.2.1, hz⟩

/-- A,B,C,D,E are numbered 0,1,2,3,4. Bounds remain in Compatible. -/
def labelClass (x : Nat) : Nat :=
  if x = 2 ∨ x = 7 then 1
  else if x = 9 then 2
  else if x = 10 ∨ x = 11 ∨ x = 14 ∨ x = 15 ∨ x = 16 then 3
  else if x = 12 ∨ x = 17 then 4
  else 0

def Compatible (x y : Nat) : Prop :=
  x < 19 ∧ y < 19 ∧ x % 5 ≠ 3 ∧ y % 5 ≠ 3 ∧
  (if labelClass x = 0 then True
   else if labelClass x = 1 then labelClass y = 0 ∨ labelClass y = 1
   else if labelClass x = 2 then labelClass y ≠ 1
   else if labelClass x = 3 then
     labelClass y = 0 ∨ labelClass y = 2 ∨ labelClass y = 3
   else labelClass y = 0 ∨ labelClass y = 2)

instance (x y : Nat) : Decidable (Compatible x y) := by
  unfold Compatible
  infer_instance

def incomingB (x : Symbol) (q : ProductState) : Bool :=
  ((#[[0, 1, 2], [0, 1], [10, 11, 12], [9, 10, 11], [0, 1, 2, 4], [0, 1, 4, 9], [9, 10, 11, 12, 14], [9, 10, 11, 14], [4, 5, 6, 7], [4, 5, 6, 9], [9, 14, 15, 16, 17], [14, 15, 16], [4, 5, 6, 7], [4, 5, 6, 9], [9, 14, 15, 16, 17], [14, 15, 16]] : Array (List Nat)).getD q.val []).contains x.val

def outgoingB (x : Symbol) (p : ProductState) : Bool :=
  ((#[[0, 1, 2], [10, 11, 12], [0, 1], [9, 10, 11], [4, 5, 6, 7], [9, 14, 15, 16, 17], [4, 5, 6, 9], [14, 15, 16], [0, 1, 2, 4], [9, 10, 11, 12, 14], [0, 1, 4, 9], [9, 10, 11, 14], [4, 5, 6, 7], [9, 14, 15, 16, 17], [4, 5, 6, 9], [14, 15, 16]] : Array (List Nat)).getD p.val []).contains x.val

theorem edgeB_masks : ∀ p q : ProductState, ∀ x : Symbol,
    edgeB x p q = true → incomingB x q = true ∧ outgoingB x p = true := by
  decide

theorem masks_compatible : ∀ q : ProductState, ∀ x : Symbol,
    incomingB x q = true → ∀ w : Symbol,
    outgoingB w q = true → Compatible x.val w.val := by
  decide

/-- Both label facts use the SAME shared state. -/
theorem edgeB_adjacent : ∀ p q : ProductState, ∀ x : Symbol,
    edgeB x p q = true → ∀ r : ProductState, ∀ w : Symbol,
    edgeB w q r = true → Compatible x.val w.val := by
  intro p q x hx r w hw
  exact masks_compatible q x (edgeB_masks p q x hx).1 w
    (edgeB_masks q r w hw).2

theorem adjacent_local_compatible {x w : Nat} {s t u v : Symbol}
    {p0 p1 p2 q0 q1 q2 : State}
    (hx : Local s p0 p1 x) (hy : Local t q0 q1 s.val) (ht : t.val ≤ 9)
    (hw : Local u p1 p2 w) (hu : Local v q1 q2 u.val) (hv : v.val ≤ 9) :
    Compatible x w := by
  let xx : Symbol := ⟨x, hx.1⟩
  let ww : Symbol := ⟨w, hw.1⟩
  exact edgeB_adjacent (pack p0 q0) (pack p1 q1) xx
    (edgeB_of_local xx s t p0 p1 q0 q1 hx hy ht)
    (pack p2 q2) ww (edgeB_of_local ww u v p1 p2 q1 q2 hw hu hv)

def scalarLabels : List Nat := (List.range 19).filter (fun x => decide (x % 5 ≠ 3))
def compatiblePairs : List (Nat × Nat) :=
  (List.range 19).flatMap (fun x =>
    ((List.range 19).filter (fun y => decide (Compatible x y))).map (fun y => (x,y)))
def excludedScalarPairs : List (Nat × Nat) :=
  scalarLabels.flatMap (fun x =>
    (scalarLabels.filter (fun y => decide (¬ Compatible x y))).map (fun y => (x,y)))

theorem scalar_label_count : scalarLabels.length = 15 := by decide
theorem compatible_pair_count : compatiblePairs.length = 169 := by decide
theorem excluded_scalar_pair_count : excludedScalarPairs.length = 56 := by decide
theorem two_nine_excluded : ¬ Compatible 2 9 := by decide

#print axioms edgeB_of_local
#print axioms edgeB_adjacent
#print axioms adjacent_local_compatible
#print axioms scalar_label_count
#print axioms compatible_pair_count
#print axioms excluded_scalar_pair_count
#print axioms two_nine_excluded

end P196.Actual196NongrowthAdjacency
