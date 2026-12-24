import P196.Agent104P620Witness.PrefixInverse

/-! Exact regular-product acceptance contract for the existing prefix inverse.
The arbitrary target transition relation may be a DFA or NFA. NoOverflow has
unrestricted terminal carries; OverflowTail retains its final carry witness.
This file proves the symbolic semantic contract, not a numerical automaton
certificate or a bridge across short complete-word boundaries. -/
namespace Direct196Overflow.RegularInverse
open SevenColumn
universe u
variable {Q : Type u}

def Run (δ : Q → Nat → Q → Prop) : Q → List Nat → Q → Prop
  | q, [], r => q = r
  | q, a :: s, r => ∃ q', δ q a q' ∧ Run δ q' s r

def Accepts (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (q : Q) (p : List Nat) : Prop :=
  ∃ r, Run δ q p r ∧ F r

/-- Product states retain both carries. Empty-tail acceptance imposes no
equality between them, exactly as in NoOverflow.nil. -/
def noAccept (δ : Q → Nat → Q → Prop) (F : Q → Prop) :
    Nat → Nat → Q → List Nat → Prop
  | _, _, q, [] => F q
  | x, y, q, a :: s =>
      a < 19 ∧ ∃ z, z < 2 ∧ carry a z = y ∧
        ∃ r, δ q (lowDigit a x + lowDigit a z) r ∧
          noAccept δ F (carry a x) z r s

/-- The shifted branch additionally retains the previous source coefficient.
Its terminal condition is exactly OverflowTail.nil. -/
def overflowAccept (δ : Q → Nat → Q → Prop) (F : Q → Prop) :
    Nat → Nat → Nat → Q → List Nat → Prop
  | prev, _, y, q, [] => F q ∧ ∃ z, z < 2 ∧ carry prev z = y
  | prev, x, y, q, a :: s =>
      a < 19 ∧ ∃ z, z < 2 ∧ carry prev z = y ∧
        ∃ r, δ q (lowDigit a x + lowDigit prev z) r ∧
          overflowAccept δ F a (carry a x) z r s

/-- The source is nonempty with a positive first coefficient. Both exact
LongCompatible branches are retained. -/
def preAccept (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (q : Q) : List Nat → Prop
  | [] => False
  | a :: s => 0 < a ∧
      (noAccept δ F 0 0 q (a :: s) ∨
        (a < 19 ∧ ∃ r, δ q (1 + lowDigit a 0) r ∧
          overflowAccept δ F a (carry a 0) 1 r s))

private theorem noAccept_sound (δ : Q → Nat → Q → Prop) (F : Q → Prop) :
    ∀ (s : List Nat) (x y : Nat) (q : Q),
      noAccept δ F x y q s →
      ∃ p r, Run δ q p r ∧ F r ∧ NoOverflow p s x y
  | [], x, y, q, h => ⟨[], q, rfl, h, NoOverflow.nil x y⟩
  | a :: s, x, y, q, h => by
      rcases h with ⟨ha, z, hz, hy, q', hedge, htail⟩
      obtain ⟨p, r, hrun, hfinal, hno⟩ :=
        noAccept_sound δ F s (carry a x) z q' htail
      exact ⟨(lowDigit a x + lowDigit a z) :: p, r,
        ⟨q', hedge, hrun⟩, hfinal, NoOverflow.cons ha hz hy rfl hno⟩

private theorem noAccept_complete (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    {p s : List Nat} {x y : Nat} (h : NoOverflow p s x y)
    (q r : Q) (hrun : Run δ q p r) (hfinal : F r) :
    noAccept δ F x y q s := by
  induction h generalizing q with
  | nil x y =>
      change q = r at hrun
      subst q
      exact hfinal
  | @cons p s v a x y z ha hz hy hv tail ih =>
      rcases hrun with ⟨q', hedge, htail⟩
      refine ⟨ha, z, hz, hy, q', ?_, ih q' htail⟩
      rw [←hv]
      exact hedge

theorem noAccept_iff (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (x y : Nat) (q : Q) (s : List Nat) :
    noAccept δ F x y q s ↔
      ∃ p r, Run δ q p r ∧ F r ∧ NoOverflow p s x y := by
  constructor
  · exact noAccept_sound δ F s x y q
  · rintro ⟨p, r, hrun, hfinal, hno⟩
    exact noAccept_complete δ F hno q r hrun hfinal

private theorem overflowAccept_sound (δ : Q → Nat → Q → Prop) (F : Q → Prop) :
    ∀ (s : List Nat) (prev x y : Nat) (q : Q),
      overflowAccept δ F prev x y q s →
      ∃ p r, Run δ q p r ∧ F r ∧ OverflowTail p s prev x y
  | [], prev, x, y, q, h =>
      ⟨[], q, rfl, h.1, OverflowTail.nil h.2⟩
  | a :: s, prev, x, y, q, h => by
      rcases h with ⟨ha, z, hz, hy, q', hedge, htail⟩
      obtain ⟨p, r, hrun, hfinal, hov⟩ :=
        overflowAccept_sound δ F s a (carry a x) z q' htail
      exact ⟨(lowDigit a x + lowDigit prev z) :: p, r,
        ⟨q', hedge, hrun⟩, hfinal, OverflowTail.cons ha hz hy rfl hov⟩

private theorem overflowAccept_complete (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    {p s : List Nat} {prev x y : Nat} (h : OverflowTail p s prev x y)
    (q r : Q) (hrun : Run δ q p r) (hfinal : F r) :
    overflowAccept δ F prev x y q s := by
  induction h generalizing q with
  | nil terminal =>
      change q = r at hrun
      subst q
      exact ⟨hfinal, terminal⟩
  | @cons p s v a prev x y z ha hz hy hv tail ih =>
      rcases hrun with ⟨q', hedge, htail⟩
      refine ⟨ha, z, hz, hy, q', ?_, ih q' htail⟩
      rw [←hv]
      exact hedge

theorem overflowAccept_iff (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (prev x y : Nat) (q : Q) (s : List Nat) :
    overflowAccept δ F prev x y q s ↔
      ∃ p r, Run δ q p r ∧ F r ∧ OverflowTail p s prev x y := by
  constructor
  · exact overflowAccept_sound δ F s prev x y q
  · rintro ⟨p, r, hrun, hfinal, hov⟩
    exact overflowAccept_complete δ F hov q r hrun hfinal

/-- Exact existential preimage language. This is the semantic contract used by
the bounded product/subset prototype; physical centre constraints are absent
because the underlying prefix relation has none. -/
theorem preAccept_iff (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (q : Q) (s : List Nat) :
    preAccept δ F q s ↔
      ∃ p, Accepts δ F q p ∧ LongCompatible p s := by
  constructor
  · intro h
    cases s with
    | nil => exact False.elim h
    | cons a s =>
        rcases h with ⟨hpos, hno | hov⟩
        · obtain ⟨p, r, hrun, hfinal, hcomp⟩ :=
            (noAccept_iff δ F 0 0 q (a :: s)).mp hno
          exact ⟨p, ⟨r, hrun, hfinal⟩, LongCompatible.noOverflow hpos hcomp⟩
        · rcases hov with ⟨ha, q', hedge, htail⟩
          obtain ⟨p, r, hrun, hfinal, hcomp⟩ :=
            (overflowAccept_iff δ F a (carry a 0) 1 q' s).mp htail
          exact ⟨(1 + lowDigit a 0) :: p, ⟨r, ⟨q', hedge, hrun⟩, hfinal⟩,
            LongCompatible.overflow hpos ha rfl hcomp⟩
  · rintro ⟨p, ⟨r, hrun, hfinal⟩, hcomp⟩
    cases hcomp with
    | @noOverflow p s a hpos hno =>
        exact ⟨hpos, Or.inl ((noAccept_iff δ F 0 0 q (a :: s)).mpr
          ⟨p, r, hrun, hfinal, hno⟩)⟩
    | @overflow p s v a hpos ha hv hov =>
        rcases hrun with ⟨q', hedge, htail⟩
        refine ⟨hpos, Or.inr ⟨ha, q', ?_, ?_⟩⟩
        · rw [←hv]
          exact hedge
        · exact (overflowAccept_iff δ F a (carry a 0) 1 q' s).mpr
            ⟨p, r, htail, hfinal, hov⟩

#print axioms noAccept_iff
#print axioms overflowAccept_iff
#print axioms preAccept_iff
end Direct196Overflow.RegularInverse
