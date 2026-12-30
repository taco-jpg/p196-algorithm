import P196.AdjacentDigitStatistics.AdjacentOnes.Source

/-! Literal spatial graph and general path/cycle pumping. -/
namespace P196.PaperAdjacentOnes

abbrev PositionState (p : Nat) := Fin p → Port

def canonicalState (p : Nat) (g : Nat → Bool) : PositionState p :=
  fun t => rootPort (g t.val)

/-- One spatial edge records the entire bounded temporal coefficient
and carry history, including exact closure after p original time steps. -/
structure PositionColumn (p : Nat) (g : Nat → Bool) (s o : PositionState p) where
  coefficient : Nat → Nat
  carry : Nat → Bool
  bounded : ∀ t, t ≤ p → coefficient t ≤ 18
  closed : coefficient p=coefficient 0
  steps : ∀ t, ∀ ht : t < p,
    SourceStep (g t) (s ⟨t,ht⟩) (coefficient t) (carry t) (coefficient (t+1)) (o ⟨t,ht⟩)

def PositionEdge (p : Nat) (g : Nat → Bool) (s o : PositionState p) : Prop :=
  Nonempty (PositionColumn p g s o)

inductive Walk {α : Type} (R : α → α → Prop) : Nat → α → α → Prop
  | nil (x : α) : Walk R 0 x x
  | cons {n : Nat} {x y z : α} : R x y → Walk R n y z → Walk R (n+1) x z

theorem Walk.append {α : Type} {R : α → α → Prop} {a b : Nat} {x y z : α}
    (h : Walk R a x y) (h' : Walk R b y z) : Walk R (a+b) x z := by
  induction h with
  | nil x => simpa using h'
  | cons he hp ih => simpa only [Nat.add_assoc,Nat.add_comm 1 b] using Walk.cons he (ih h')

theorem Walk.repeat {α : Type} {R : α → α → Prop} {l : Nat} {x : α}
    (h : Walk R l x x) (m : Nat) : Walk R (l*m) x x := by
  induction m with
  | zero => exact Walk.nil x
  | succ m ih => simpa only [Nat.mul_succ] using ih.append h

theorem Walk.prefix {α : Type} {R : α → α → Prop} {n : Nat} {x y : α}
    (h : Walk R n x y) (m : Nat) (hm : m ≤ n) : ∃ z, Walk R m x z := by
  induction m generalizing n x y with
  | zero => exact ⟨x,Walk.nil x⟩
  | succ m ih =>
    cases h with
    | nil x => omega
    | cons he hp =>
      obtain ⟨z,hz⟩ := ih hp (by omega)
      exact ⟨z,Walk.cons he hz⟩

theorem Walk.vertices {α : Type} {R : α → α → Prop} {n : Nat} {x y : α}
    (h : Walk R n x y) :
    ∃ v : Nat → α, v 0=x ∧ v n=y ∧ ∀ i, i < n → R (v i) (v (i+1)) := by
  induction h with
  | nil x => exact ⟨fun _ => x,rfl,rfl,by intro i hi; omega⟩
  | @cons n x z y he hp ih =>
    obtain ⟨v,h0,hn,hv⟩ := ih
    let w : Nat → α := fun t => if t=0 then x else v (t-1)
    refine ⟨w,by simp [w],by simpa [w] using hn,?_⟩
    intro i hi
    cases i with
    | zero => simpa [w,h0] using he
    | succ i => simpa [w] using hv i (by omega)

/-- Reaching a positive closed walk suffices; simplicity or a computed
strongly connected component decomposition is not assumed. -/
def ReachableCycle {α : Type} (R : α → α → Prop) (root : α) : Prop :=
  ∃ x d l, 0 < l ∧ Walk R d root x ∧ Walk R l x x

theorem reachable_cycle_arbitrary_prefix {α : Type} {R : α → α → Prop} {root : α}
    (h : ReachableCycle R root) (n : Nat) : ∃ y, Walk R n root y := by
  obtain ⟨x,d,l,hl,hd,hc⟩ := h
  have hr := hd.append (hc.repeat n)
  apply hr.prefix n
  have hn : n ≤ l*n := by
    have ht := Nat.mul_le_mul_right n hl
    simpa only [Nat.one_mul] using ht
  omega

/-- Every genuine graph walk supplies a source port prefix.  All temporal
histories are chosen from the actual edges, not from a supplied transfer table. -/
noncomputable def prefixOfWalk {p n : Nat} {g : Nat → Bool} {q : PositionState p}
    (h : Walk (PositionEdge p g) n (canonicalState p g) q) : SourcePrefix p n g := by
  classical
  let v := Classical.choose h.vertices
  have h0 : v 0=canonicalState p g := (Classical.choose_spec h.vertices).1
  have hv : ∀ i, i < n → PositionEdge p g (v i) (v (i+1)) :=
    (Classical.choose_spec h.vertices).2.2
  let col (i : Nat) (hi : i < n) := Classical.choice (hv i hi)
  let x : Nat → Nat → Nat := fun i => if hi : i < n then (col i hi).coefficient else fun _ => 0
  let c : Nat → Nat → Bool := fun i => if hi : i < n then (col i hi).carry else fun _ => false
  let s : Nat → Nat → Port := fun i t => if ht : t < p then v i ⟨t,ht⟩ else ⟨0,0,0⟩
  refine ⟨x,s,c,?_,?_,?_,?_⟩
  · intro i hi t ht
    simpa only [x,dif_pos hi] using (col i hi).bounded t ht
  · intro i hi
    simpa only [x,dif_pos hi] using (col i hi).closed
  · intro i hi t ht
    simpa only [x,c,s,dif_pos hi,dif_pos ht] using (col i hi).steps t ht
  · intro t ht
    simp only [s,dif_pos ht,h0,canonicalState]

end P196.PaperAdjacentOnes
