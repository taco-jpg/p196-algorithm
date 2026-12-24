import Std

/-! Four-pair complementary-digit windows for the literal predecessor proof in
`reports/dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md`, Sections 6--7. The finite inverse program follows
`calculation/dynamics/repunit-renewal/first-exit-rigidity/repunit_renewal.py`, `previous` and `check_history`.
The ordinary decimal semantics are proved separately; these definitions alone
make no claim about integer orbits. -/

namespace PaperX07Predecessors

structure Prefix where
  r0 : Int
  r1 : Int
  r2 : Int
  r3 : Int
  deriving DecidableEq, Repr

def Prefix.toList (r : Prefix) : List Int := [r.r0, r.r1, r.r2, r.r3]

def Prefix.low (r : Prefix) : Int := r.r0 + 10 * r.r1 + 100 * r.r2 + 1000 * r.r3

def Prefix.high (r : Prefix) : Int := 1000 * r.r0 + 100 * r.r1 + 10 * r.r2 + r.r3

def bit (b : Bool) : Int := if b then 1 else 0

def ofBlocks (low high : Int) : Prefix :=
  ⟨low % 10 - high / 1000 % 10,
    low / 10 % 10 - high / 100 % 10,
    low / 100 % 10 - high / 10 % 10,
    low / 1000 % 10 - high % 10⟩

def Valid (r : Prefix) : Prop :=
  -9 < r.r0 ∧ r.r0 ≤ 9 ∧
  -9 ≤ r.r1 ∧ r.r1 ≤ 9 ∧
  -9 ≤ r.r2 ∧ r.r2 ≤ 9 ∧
  -9 ≤ r.r3 ∧ r.r3 ≤ 9

instance (r : Prefix) : Decidable (Valid r) := inferInstanceAs (Decidable (_ ∧ _))

/-- `growth` is the real change in quotient digit length; `inner` is the
single unresolved borrow into the high four-digit block. -/
def WindowStep (r s : Prefix) (growth inner : Bool) : Prop :=
  let upper := -r.high - bit inner + 10000 * bit growth
  0 ≤ upper ∧ upper < 10000 ∧
  s = ofBlocks ((r.low - 1) % 10000)
    (if growth then 8000 + upper / 10 else upper)

instance (r s : Prefix) (g b : Bool) : Decidable (WindowStep r s g b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- All arithmetic possibilities after forgetting the unobserved interior. -/
def Precedes (r s : Prefix) : Prop :=
  Valid r ∧ ∃ growth inner : Bool, WindowStep r s growth inner

instance (r s : Prefix) : Decidable (Precedes r s) :=
  inferInstanceAs (Decidable (_ ∧ _))

def doubling : Prefix := ⟨7, -5, -2, 7⟩
def doublingPredecessor : Prefix := ⟨-1, -7, -6, 9⟩
def shortCandidates : List Prefix := [⟨5, 0, -5, 0⟩, ⟨5, 0, 0, -5⟩, ⟨5, 0, 0, 0⟩]

structure BackState where
  past : List Int
  lower : Bool
  upper : Bool
  lag : Int
  deriving DecidableEq, Repr

def choices : List Int := (List.range 19).map (fun j : Nat => (j : Int) - 9)

def backStep (growth : Bool) (want : Int) (s : BackState) : List BackState :=
  choices.flatMap fun r =>
    [false, true].filterMap fun inner =>
      let a := r - bit s.lower
      let b := -r - bit inner
      if (s.past = [] ∧ r = -9) ∨ decide (b < 0) != s.upper ∨
          a % 10 - (if growth then s.lag else b % 10) != want then none
      else some ⟨s.past ++ [r], decide (a < 0), inner, b % 10⟩

def backRun (growth : Bool) : List Int → List BackState → List BackState
  | [], states => states
  | want :: rest, states => backRun growth rest (states.flatMap (backStep growth want))

def asPrefix (xs : List Int) : Option Prefix :=
  match xs with
  | [a, b, c, d] => some ⟨a, b, c, d⟩
  | _ => none

def previous (target : Prefix) (growth : Bool) : List Prefix :=
  (backRun growth target.toList [⟨[], true, growth, 8⟩]).filterMap
    (fun s => asPrefix s.past)

def previousLayer (targets : List Prefix) : List Prefix :=
  ((targets.flatMap fun target => previous target false ++ previous target true)).eraseDups

def layers : Nat → List Prefix
  | 0 => shortCandidates
  | n + 1 => previousLayer (layers n)

end PaperX07Predecessors
