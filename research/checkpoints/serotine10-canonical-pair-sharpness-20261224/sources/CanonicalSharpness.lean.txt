import P196.Actual196NongrowthAdjacency.Profiles

/-!
Every Compatible pair occurs in a positive canonical ordinary number whose
first palindrome is exactly three genuine nongrowth additions later.
These are explicit ordinary witnesses, not members of the orbit of 196.
Original decimal reversal, canonical representation, carries, and columns
are checked directly. No graph-search correctness is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.CanonicalSharpness

open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def digit (n i : Nat) : Nat := n / 10 ^ i % 10

def FiniteCanonical (n L : Nat) : Prop :=
  0 < L ∧ 0 < digit n (L - 1) ∧ value (digit n) L = n

instance (n L : Nat) : Decidable (FiniteCanonical n L) := by
  unfold FiniteCanonical
  infer_instance

theorem finiteCanonical_sound {n L : Nat} (h : FiniteCanonical n L) :
    Canonical n (digit n) L := by
  refine ⟨h.1, ?_, h.2.1, h.2.2⟩
  intro i _
  have hm := Nat.mod_lt (n / 10 ^ i) (by decide : 0 < 10)
  change n / 10 ^ i % 10 ≤ 9
  omega

structure Witness where
  n : Nat
  width : Nat
  index : Nat
  deriving Repr, DecidableEq

def Satisfies (w : Witness) (x y : Nat) : Prop :=
  0 < w.n ∧
  FiniteCanonical w.n w.width ∧
  FiniteCanonical (step w.n) w.width ∧
  FiniteCanonical (step (step w.n)) w.width ∧
  FiniteCanonical (step (step (step w.n))) w.width ∧
  carry (columnSum (digit w.n) w.width) w.width = 0 ∧
  carry (columnSum (digit (step w.n)) w.width) w.width = 0 ∧
  carry (columnSum (digit (step (step w.n))) w.width) w.width = 0 ∧
  ¬ Palindrome w.n ∧ ¬ Palindrome (step w.n) ∧
  ¬ Palindrome (step (step w.n)) ∧ Palindrome (step (step (step w.n))) ∧
  w.index + 1 < w.width ∧
  columnSum (digit w.n) w.width w.index = x ∧
  columnSum (digit w.n) w.width (w.index + 1) = y

instance (w : Witness) (x y : Nat) : Decidable (Satisfies w x y) := by
  unfold Satisfies
  infer_instance

/-- An ordinary, actual-carry witness. All four words have the SAME width,
and the first three transitions have their own actual zero terminal carries.
The original time0 word is also required not to be a palindrome. -/
def OrdinaryFirstHitPair (x y : Nat) : Prop :=
  ∃ n L i, 0 < n ∧
    (∀ k, k ≤ 3 → Canonical (orbit n k) (digit (orbit n k)) L) ∧
    (∀ k, k < 3 → carry (columnSum (digit (orbit n k)) L) L = 0) ∧
    Palindrome (orbit n 3) ∧ (∀ k, k < 3 → ¬ Palindrome (orbit n k)) ∧
    i + 1 < L ∧ columnSum (digit n) L i = x ∧
    columnSum (digit n) L (i + 1) = y

theorem satisfies_sound {w : Witness} {x y : Nat} (h : Satisfies w x y) :
    OrdinaryFirstHitPair x y := by
  rcases h with ⟨hn, h0, h1, h2, h3, hc0, hc1, hc2,
    hp0, hp1, hp2, hp3, hi, hx, hy⟩
  refine ⟨w.n, w.width, w.index, hn, ?_, ?_, hp3, ?_, hi, hx, hy⟩
  · intro k hk
    have cases_k : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases_k with rfl | rfl | rfl | rfl
    · exact finiteCanonical_sound h0
    · exact finiteCanonical_sound h1
    · exact finiteCanonical_sound h2
    · exact finiteCanonical_sound h3
  · intro k hk
    have cases_k : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases_k with rfl | rfl | rfl
    · exact hc0
    · exact hc1
    · exact hc2
  · intro k hk
    have cases_k : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases_k with rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · exact hp2

def witnessTable : Array Witness := #[
  ⟨21990000006600, 14, 5⟩, ⟨21990010006600, 14, 5⟩, ⟨21990020006600, 14, 5⟩, ⟨0, 0, 0⟩, ⟨2199004960006600, 16, 5⟩, ⟨2199005000006600, 16, 5⟩, ⟨2199006000006600, 16, 5⟩, ⟨2199007000006600, 16, 5⟩, ⟨0, 0, 0⟩, ⟨2199009960006600, 16, 5⟩, ⟨2199009001006600, 16, 5⟩, ⟨2199009002006600, 16, 5⟩, ⟨2199009003006600, 16, 5⟩, ⟨0, 0, 0⟩, ⟨2199009955006600, 16, 5⟩, ⟨2199009006006600, 16, 5⟩, ⟨2199009007006600, 16, 5⟩, ⟨2199009008006600, 16, 5⟩, ⟨0, 0, 0⟩,
  ⟨21990100006600, 14, 5⟩, ⟨21990110006600, 14, 5⟩, ⟨21990120006600, 14, 5⟩, ⟨0, 0, 0⟩, ⟨2199014960006600, 16, 5⟩, ⟨2199015000006600, 16, 5⟩, ⟨2199016000006600, 16, 5⟩, ⟨2199017000006600, 16, 5⟩, ⟨0, 0, 0⟩, ⟨2199019960006600, 16, 5⟩, ⟨2199019001006600, 16, 5⟩, ⟨2199019002006600, 16, 5⟩, ⟨2199019003006600, 16, 5⟩, ⟨0, 0, 0⟩, ⟨2199019955006600, 16, 5⟩, ⟨2199019006006600, 16, 5⟩, ⟨2199019007006600, 16, 5⟩, ⟨2199019008006600, 16, 5⟩, ⟨0, 0, 0⟩,
  ⟨21990200006600, 14, 5⟩, ⟨21990210006600, 14, 5⟩, ⟨21990220006600, 14, 5⟩, ⟨0, 0, 0⟩, ⟨2199024960006600, 16, 5⟩, ⟨2199025000006600, 16, 5⟩, ⟨2199026000006600, 16, 5⟩, ⟨2199027000006600, 16, 5⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨219900940006006600, 18, 7⟩, ⟨219900941006006600, 18, 7⟩, ⟨219900942006006600, 18, 7⟩, ⟨0, 0, 0⟩, ⟨21990094496001006600, 20, 7⟩, ⟨21990094500001006600, 20, 7⟩, ⟨21990094600001006600, 20, 7⟩, ⟨21990094700001006600, 20, 7⟩, ⟨0, 0, 0⟩, ⟨219900499600006600, 18, 6⟩, ⟨21990054900100006600, 20, 7⟩, ⟨21990054900200006600, 20, 7⟩, ⟨21990054900300006600, 20, 7⟩, ⟨0, 0, 0⟩, ⟨219900499550006600, 18, 6⟩, ⟨219900490060006600, 18, 6⟩, ⟨219900490070006600, 18, 6⟩, ⟨219900490080006600, 18, 6⟩, ⟨0, 0, 0⟩,
  ⟨2199005000006600, 16, 6⟩, ⟨2199005100006600, 16, 6⟩, ⟨2199005200006600, 16, 6⟩, ⟨0, 0, 0⟩, ⟨219900549100006600, 18, 6⟩, ⟨219900550000006600, 18, 6⟩, ⟨219900560000006600, 18, 6⟩, ⟨219900570000006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨219900599100006600, 18, 6⟩, ⟨219900590010006600, 18, 6⟩, ⟨219900590020006600, 18, 6⟩, ⟨219900590030006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨219900599050006600, 18, 6⟩, ⟨219900590060006600, 18, 6⟩, ⟨219900590070006600, 18, 6⟩, ⟨219900590080006600, 18, 6⟩, ⟨0, 0, 0⟩,
  ⟨2199006000006600, 16, 6⟩, ⟨2199006100006600, 16, 6⟩, ⟨2199006200006600, 16, 6⟩, ⟨0, 0, 0⟩, ⟨219900649100006600, 18, 6⟩, ⟨219900650000006600, 18, 6⟩, ⟨219900660000006600, 18, 6⟩, ⟨219900670000006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨219900699100006600, 18, 6⟩, ⟨219900690010006600, 18, 6⟩, ⟨219900690020006600, 18, 6⟩, ⟨219900690030006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨219900699050006600, 18, 6⟩, ⟨219900690060006600, 18, 6⟩, ⟨219900690070006600, 18, 6⟩, ⟨219900690080006600, 18, 6⟩, ⟨0, 0, 0⟩,
  ⟨2199007000006600, 16, 6⟩, ⟨2199007100006600, 16, 6⟩, ⟨2199007200006600, 16, 6⟩, ⟨0, 0, 0⟩, ⟨219900749100006600, 18, 6⟩, ⟨219900750000006600, 18, 6⟩, ⟨219900760000006600, 18, 6⟩, ⟨219900770000006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨219900990006006600, 18, 7⟩, ⟨219900991006006600, 18, 7⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨21990099450001006600, 20, 7⟩, ⟨21990099500001006600, 20, 7⟩, ⟨21990099600001006600, 20, 7⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900999600006600, 18, 6⟩, ⟨21990059900100006600, 20, 7⟩, ⟨21990059900200006600, 20, 7⟩, ⟨21990059900300006600, 20, 7⟩, ⟨0, 0, 0⟩, ⟨219900999550006600, 18, 6⟩, ⟨219900990060006600, 18, 6⟩, ⟨219900990070006600, 18, 6⟩, ⟨219900990080006600, 18, 6⟩, ⟨0, 0, 0⟩,
  ⟨2199009001006600, 16, 6⟩, ⟨2199009101006600, 16, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900945001006600, 18, 6⟩, ⟨219900950001006600, 18, 6⟩, ⟨219900960001006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900995001006600, 18, 6⟩, ⟨219900990011006600, 18, 6⟩, ⟨219900990021006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900995051006600, 18, 6⟩, ⟨219900990061006600, 18, 6⟩, ⟨219900990071006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨2199009002006600, 16, 6⟩, ⟨2199009102006600, 16, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900945002006600, 18, 6⟩, ⟨219900950002006600, 18, 6⟩, ⟨219900960002006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900995002006600, 18, 6⟩, ⟨219900990012006600, 18, 6⟩, ⟨219900990022006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900995052006600, 18, 6⟩, ⟨219900990062006600, 18, 6⟩, ⟨219900990072006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨2199009003006600, 16, 6⟩, ⟨2199009103006600, 16, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900945003006600, 18, 6⟩, ⟨219900950003006600, 18, 6⟩, ⟨219900960003006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900995003006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨219900990056006600, 18, 7⟩, ⟨219900991056006600, 18, 7⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨21990099450051006600, 20, 7⟩, ⟨21990099500051006600, 20, 7⟩, ⟨21990099600051006600, 20, 7⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900599050006600, 18, 7⟩, ⟨21990059900150006600, 20, 7⟩, ⟨21990059900250006600, 20, 7⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900995055006600, 18, 6⟩, ⟨219900990065006600, 18, 6⟩, ⟨219900990075006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨2199009006006600, 16, 6⟩, ⟨2199009106006600, 16, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900940006006600, 18, 6⟩, ⟨219900950006006600, 18, 6⟩, ⟨219900960006006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900990006006600, 18, 6⟩, ⟨219900990016006600, 18, 6⟩, ⟨219900990026006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900990056006600, 18, 6⟩, ⟨219900990066006600, 18, 6⟩, ⟨219900990076006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨2199009007006600, 16, 6⟩, ⟨2199009107006600, 16, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900940007006600, 18, 6⟩, ⟨219900950007006600, 18, 6⟩, ⟨219900960007006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900990007006600, 18, 6⟩, ⟨219900990017006600, 18, 6⟩, ⟨219900990027006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900990057006600, 18, 6⟩, ⟨219900990067006600, 18, 6⟩, ⟨219900990077006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨2199009008006600, 16, 6⟩, ⟨2199009108006600, 16, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900940008006600, 18, 6⟩, ⟨219900950008006600, 18, 6⟩, ⟨219900960008006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨219900990008006600, 18, 6⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩,
  ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩
]

def witness (x y : Nat) : Witness := witnessTable.getD (19 * x + y) ⟨0,0,0⟩

theorem checked_row_00 : ∀ y : Symbol,
    Compatible 0 y.val → Satisfies (witness 0 y.val) 0 y.val := by
  decide

theorem checked_row_01 : ∀ y : Symbol,
    Compatible 1 y.val → Satisfies (witness 1 y.val) 1 y.val := by
  decide

theorem checked_row_02 : ∀ y : Symbol,
    Compatible 2 y.val → Satisfies (witness 2 y.val) 2 y.val := by
  decide

theorem checked_row_03 : ∀ y : Symbol,
    Compatible 3 y.val → Satisfies (witness 3 y.val) 3 y.val := by
  decide

theorem checked_row_04 : ∀ y : Symbol,
    Compatible 4 y.val → Satisfies (witness 4 y.val) 4 y.val := by
  decide

theorem checked_row_05 : ∀ y : Symbol,
    Compatible 5 y.val → Satisfies (witness 5 y.val) 5 y.val := by
  decide

theorem checked_row_06 : ∀ y : Symbol,
    Compatible 6 y.val → Satisfies (witness 6 y.val) 6 y.val := by
  decide

theorem checked_row_07 : ∀ y : Symbol,
    Compatible 7 y.val → Satisfies (witness 7 y.val) 7 y.val := by
  decide

theorem checked_row_08 : ∀ y : Symbol,
    Compatible 8 y.val → Satisfies (witness 8 y.val) 8 y.val := by
  decide

theorem checked_row_09 : ∀ y : Symbol,
    Compatible 9 y.val → Satisfies (witness 9 y.val) 9 y.val := by
  decide

theorem checked_row_10 : ∀ y : Symbol,
    Compatible 10 y.val → Satisfies (witness 10 y.val) 10 y.val := by
  decide

theorem checked_row_11 : ∀ y : Symbol,
    Compatible 11 y.val → Satisfies (witness 11 y.val) 11 y.val := by
  decide

theorem checked_row_12 : ∀ y : Symbol,
    Compatible 12 y.val → Satisfies (witness 12 y.val) 12 y.val := by
  decide

theorem checked_row_13 : ∀ y : Symbol,
    Compatible 13 y.val → Satisfies (witness 13 y.val) 13 y.val := by
  decide

theorem checked_row_14 : ∀ y : Symbol,
    Compatible 14 y.val → Satisfies (witness 14 y.val) 14 y.val := by
  decide

theorem checked_row_15 : ∀ y : Symbol,
    Compatible 15 y.val → Satisfies (witness 15 y.val) 15 y.val := by
  decide

theorem checked_row_16 : ∀ y : Symbol,
    Compatible 16 y.val → Satisfies (witness 16 y.val) 16 y.val := by
  decide

theorem checked_row_17 : ∀ y : Symbol,
    Compatible 17 y.val → Satisfies (witness 17 y.val) 17 y.val := by
  decide

theorem checked_row_18 : ∀ y : Symbol,
    Compatible 18 y.val → Satisfies (witness 18 y.val) 18 y.val := by
  decide

theorem all_compatible_checks (x y : Symbol) (h : Compatible x.val y.val) :
    Satisfies (witness x.val y.val) x.val y.val := by
  have hx := x.isLt
  have hx_cases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 ∨ x.val = 9 ∨ x.val = 10 ∨ x.val = 11 ∨ x.val = 12 ∨ x.val = 13 ∨ x.val = 14 ∨ x.val = 15 ∨ x.val = 16 ∨ x.val = 17 ∨ x.val = 18 := by omega
  rcases hx_cases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · simpa only [h0] using (checked_row_00 y (by simpa only [h0] using h))
  · simpa only [h1] using (checked_row_01 y (by simpa only [h1] using h))
  · simpa only [h2] using (checked_row_02 y (by simpa only [h2] using h))
  · simpa only [h3] using (checked_row_03 y (by simpa only [h3] using h))
  · simpa only [h4] using (checked_row_04 y (by simpa only [h4] using h))
  · simpa only [h5] using (checked_row_05 y (by simpa only [h5] using h))
  · simpa only [h6] using (checked_row_06 y (by simpa only [h6] using h))
  · simpa only [h7] using (checked_row_07 y (by simpa only [h7] using h))
  · simpa only [h8] using (checked_row_08 y (by simpa only [h8] using h))
  · simpa only [h9] using (checked_row_09 y (by simpa only [h9] using h))
  · simpa only [h10] using (checked_row_10 y (by simpa only [h10] using h))
  · simpa only [h11] using (checked_row_11 y (by simpa only [h11] using h))
  · simpa only [h12] using (checked_row_12 y (by simpa only [h12] using h))
  · simpa only [h13] using (checked_row_13 y (by simpa only [h13] using h))
  · simpa only [h14] using (checked_row_14 y (by simpa only [h14] using h))
  · simpa only [h15] using (checked_row_15 y (by simpa only [h15] using h))
  · simpa only [h16] using (checked_row_16 y (by simpa only [h16] using h))
  · simpa only [h17] using (checked_row_17 y (by simpa only [h17] using h))
  · simpa only [h18] using (checked_row_18 y (by simpa only [h18] using h))

/-- Full physical boundary conditions and exact first-hit timing remove no
additional pairs from the169-pair Compatible relation. No orbit196 inclusion
is asserted for these ordinary witnesses. -/
theorem every_compatible_pair_has_first_hit_three (x y : Symbol)
    (h : Compatible x.val y.val) : OrdinaryFirstHitPair x.val y.val :=
  satisfies_sound (all_compatible_checks x y h)

theorem witness_table_length : witnessTable.size = 361 := by decide

#print axioms finiteCanonical_sound
#print axioms satisfies_sound
#print axioms all_compatible_checks
#print axioms every_compatible_pair_has_first_hit_three
#print axioms witness_table_length

end P196.Actual196NongrowthAdjacency.CanonicalSharpness
