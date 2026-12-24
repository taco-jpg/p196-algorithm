import P196.Actual196NongrowthAdjacency.Basic
import P196.Drafts.Agent3TwoHistory.WordBridge
import P196.Direct196Nongrowth.Triple

/-!
Three original no-overflow Local tracks retain the same intermediate
coefficient at each time. Adjacent product edges share all three original
two-bit carry states. Physical-word and ordinary-orbit consumers are separate.
-/
namespace Direct196Nongrowth.TripleProduct

open P196.Agent9.InverseFibers

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev ProductState := Fin 64

/-- Reuse the original two-track state in the lower sixteen values. -/
def lower (p : ProductState) : P196.Actual196NongrowthAdjacency.ProductState :=
  ⟨p.val % 16, Nat.mod_lt _ (by decide)⟩

def first (p : ProductState) : State :=
  P196.Actual196NongrowthAdjacency.first (lower p)

def second (p : ProductState) : State :=
  P196.Actual196NongrowthAdjacency.second (lower p)

def third (p : ProductState) : State :=
  ⟨p.val / 16, by have := p.isLt; omega⟩

def pack3 (a b c : State) : ProductState :=
  ⟨(P196.Actual196NongrowthAdjacency.pack a b).val + 16 * c.val, by
    have := (P196.Actual196NongrowthAdjacency.pack a b).isLt
    have := c.isLt
    omega⟩

theorem pack3_val (a b c : State) :
    (pack3 a b c).val = a.val + 4 * b.val + 16 * c.val := rfl

@[simp] theorem lower_pack3 (a b c : State) :
    lower (pack3 a b c) = P196.Actual196NongrowthAdjacency.pack a b := by
  apply Fin.ext
  change ((P196.Actual196NongrowthAdjacency.pack a b).val +
    16 * c.val) % 16 = (P196.Actual196NongrowthAdjacency.pack a b).val
  have := (P196.Actual196NongrowthAdjacency.pack a b).isLt
  omega

@[simp] theorem first_pack3 (a b c : State) : first (pack3 a b c) = a := by
  simp only [first, lower_pack3, P196.Actual196NongrowthAdjacency.first_pack]

@[simp] theorem second_pack3 (a b c : State) : second (pack3 a b c) = b := by
  simp only [second, lower_pack3, P196.Actual196NongrowthAdjacency.second_pack]

@[simp] theorem third_pack3 (a b c : State) : third (pack3 a b c) = c := by
  apply Fin.ext
  change ((P196.Actual196NongrowthAdjacency.pack a b).val +
    16 * c.val) / 16 = c.val
  have := (P196.Actual196NongrowthAdjacency.pack a b).isLt
  omega

@[simp] theorem pack3_projections (p : ProductState) :
    pack3 (first p) (second p) (third p) = p := by
  apply Fin.ext
  change (p.val % 16 % 4 + 4 * (p.val % 16 / 4)) +
    16 * (p.val / 16) = p.val
  have h16 := Nat.mod_add_div p.val 16
  have h4 := Nat.mod_add_div (p.val % 16) 4
  omega

abbrev output := P196.Actual196NongrowthAdjacency.output

def firstOutput (x : Symbol) (p q : ProductState) : Nat :=
  output x.val (first p) (first q)

def secondOutput (x : Symbol) (p q : ProductState) : Nat :=
  output (firstOutput x p q) (second p) (second q)

def thirdOutput (x : Symbol) (p q : ProductState) : Nat :=
  output (secondOutput x p q) (third p) (third q)

/-- All six original quotient guards use the same intermediate coefficients
as the three successive original remainder outputs. -/
def QuotientGuards (x : Symbol) (p q : ProductState) : Prop :=
  (x.val + low (first p)) / 10 = low (first q) ∧
  (x.val + high (first q)) / 10 = high (first p) ∧
  (firstOutput x p q + low (second p)) / 10 = low (second q) ∧
  (firstOutput x p q + high (second q)) / 10 = high (second p) ∧
  (secondOutput x p q + low (third p)) / 10 = low (third q) ∧
  (secondOutput x p q + high (third q)) / 10 = high (third p)

instance (x : Symbol) (p q : ProductState) : Decidable (QuotientGuards x p q) := by
  unfold QuotientGuards
  infer_instance

def edgeB (x : Symbol) (p q : ProductState) : Bool :=
  decide (QuotientGuards x p q ∧ thirdOutput x p q ≤ 9)

/-- Three SAME Local rows supply the exact encoded product edge. -/
theorem edgeB_of_local (x a1 a2 a3 : Symbol)
    (p0 p1 q0 q1 r0 r1 : State)
    (h0 : Local a1 p0 p1 x.val)
    (h1 : Local a2 q0 q1 a1.val)
    (h2 : Local a3 r0 r1 a2.val)
    (h3 : a3.val ≤ 9) :
    edgeB x (pack3 p0 q0 r0) (pack3 p1 q1 r1) = true := by
  have he0 : output x.val p0 p1 = a1.val := h0.2.2.2
  have he1 : output a1.val q0 q1 = a2.val := h1.2.2.2
  have he2 : output a2.val r0 r1 = a3.val := h2.2.2.2
  simp only [edgeB, QuotientGuards, thirdOutput, secondOutput, firstOutput,
    first_pack3, second_pack3, third_pack3, he0, he1, he2, decide_eq_true_eq]
  exact ⟨⟨h0.2.1, h0.2.2.1, h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1⟩, h3⟩

private theorem output_lt (x : Nat) (p q : State) : output x p q < 19 :=
  Nat.lt_succ_of_le (Direct196Nongrowth.image_bounded x (low p) (high q))

/-- Every accepted arithmetic product edge has the SAME three original
Local rows, including all three source bounds. -/
theorem edgeB_iff_local (x : Symbol) (p q : ProductState) :
    edgeB x p q = true ↔
      ∃ a1 a2 a3 : Symbol,
        Local a1 (first p) (first q) x.val ∧
        Local a2 (second p) (second q) a1.val ∧
        Local a3 (third p) (third q) a2.val ∧ a3.val ≤ 9 := by
  constructor
  · intro he
    have h : QuotientGuards x p q ∧ thirdOutput x p q ≤ 9 := by
      simpa only [edgeB, decide_eq_true_eq] using he
    rcases h with ⟨⟨h00, h01, h10, h11, h20, h21⟩, hsmall⟩
    let a1 : Symbol := ⟨firstOutput x p q, output_lt x.val (first p) (first q)⟩
    let a2 : Symbol :=
      ⟨secondOutput x p q, output_lt (firstOutput x p q) (second p) (second q)⟩
    let a3 : Symbol :=
      ⟨thirdOutput x p q, output_lt (secondOutput x p q) (third p) (third q)⟩
    refine ⟨a1, a2, a3, ?_, ?_, ?_, hsmall⟩
    · exact ⟨x.isLt, h00, h01, rfl⟩
    · exact ⟨a1.isLt, h10, h11, rfl⟩
    · exact ⟨a2.isLt, h20, h21, rfl⟩
  · rintro ⟨a1, a2, a3, h0, h1, h2, h3⟩
    simpa only [pack3_projections] using
      edgeB_of_local x a1 a2 a3 (first p) (first q)
        (second p) (second q) (third p) (third q) h0 h1 h2 h3

/-- The existing scalar criterion replaces only the final output bound;
all original quotient guards remain in the exact edge predicate. -/
theorem edgeB_iff_guard (x : Symbol) (p q : ProductState) :
    edgeB x p q = true ↔
      QuotientGuards x p q ∧
        Direct196Nongrowth.TripleLowGuard x.val
          (low (first p) + high (first q))
          (low (second p) + high (second q))
          (low (third p) + high (third q)) := by
  have hsmall := Direct196Nongrowth.triple_image_small_iff
    x.val (low (first p)) (high (first q))
      (low (second p)) (high (second q)) (low (third p)) (high (third q))
      (Nat.le_of_lt_succ x.isLt)
      (Nat.le_of_lt_succ (low_bound (first p)))
      (Nat.le_of_lt_succ (high_bound (first q)))
      (Nat.le_of_lt_succ (low_bound (second p)))
      (Nat.le_of_lt_succ (high_bound (second q)))
      (Nat.le_of_lt_succ (low_bound (third p)))
      (Nat.le_of_lt_succ (high_bound (third q)))
  change thirdOutput x p q ≤ 9 ↔
    Direct196Nongrowth.TripleLowGuard x.val
      (low (first p) + high (first q))
      (low (second p) + high (second q))
      (low (third p) + high (third q)) at hsmall
  simp only [edgeB, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨h.1, hsmall.mp h.2⟩
  · intro h
    exact ⟨h.1, hsmall.mpr h.2⟩

/-- Only the two third-track inlet choices remain after root label one. -/
theorem one_target : ∀ q : ProductState,
    edgeB (1 : Symbol) (0 : ProductState) q = true → q = 0 ∨ q = 16 := by
  decide

private theorem zero_label_small : ∀ q : ProductState, ∀ x : Symbol,
    edgeB x (0 : ProductState) q = true → x.val ≤ 3 := by
  decide

private theorem sixteen_label_small : ∀ q : ProductState, ∀ x : Symbol,
    edgeB x (16 : ProductState) q = true → x.val ≤ 3 := by
  decide

/-- A column immediately following the forced root edge has label at most
three. Each finite check uses 64 states and 19 labels with the same state. -/
theorem zero_or_sixteen_label_small (p q : ProductState) (x : Symbol)
    (hp : p = 0 ∨ p = 16) (he : edgeB x p q = true) : x.val ≤ 3 := by
  rcases hp with rfl | rfl
  · exact zero_label_small q x he
  · exact sixteen_label_small q x he

#print axioms pack3_val
#print axioms first_pack3
#print axioms second_pack3
#print axioms third_pack3
#print axioms pack3_projections
#print axioms edgeB_of_local
#print axioms edgeB_iff_local
#print axioms edgeB_iff_guard
#print axioms one_target
#print axioms zero_or_sixteen_label_small

end Direct196Nongrowth.TripleProduct
