import Std
import P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport

/-!
A four-column scalar relaxation of nine literal folded transitions.
The candidate uses only the initial fourth coefficient and nine high-cut bits.
It does not assume a precomputed accepted-input table or a whole physical word.
All nine clock guards, the first seven triples, and all four terminal bounds
are checked before the fourth coefficient of row six is returned.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

/-- The low bit at time i; the candidate only uses i=0,...,8. -/
def cut (code i : Nat) : Nat := (code / 2 ^ i) % 2

/-- Four literal coefficients, with a high incoming carry at the cut
four positions inside the current physical width. The total high carry
must equal the prescribed clock before the emitted row is accepted. -/
def step (q : Quad) (g highBoundary : Nat) : Option Quad :=
  let h3 := (q.d + highBoundary) / 10
  let h2 := (q.c + h3) / 10
  let h1 := (q.b + h2) / 10
  let h0 := (q.a + h1) / 10
  let l1 := q.a / 10
  let l2 := (q.b + l1) / 10
  let l3 := (q.c + l2) / 10
  if h0 = g then
    if g = 0 then
      some {
        a := q.a % 10 + (q.a + h1) % 10
        b := (q.b + l1) % 10 + (q.b + h2) % 10
        c := (q.c + l2) % 10 + (q.c + h3) % 10
        d := (q.d + l3) % 10 + (q.d + highBoundary) % 10
      }
    else
      some {
        a := 1 + q.a % 10
        b := (q.b + l1) % 10 + (q.a + h1) % 10
        c := (q.c + l2) % 10 + (q.b + h2) % 10
        d := (q.d + l3) % 10 + (q.c + h3) % 10
      }
  else none

/-- Preserve the supplied row while checking its complete required triple. -/
def withPrefix (q : Quad) (a b c : Nat) : Option Quad :=
  if q.a = a ∧ q.b = b ∧ q.c = c then some q else none

/-- Clock 010100100, with triples
749,14818,51317,11716,2914,599,1199 at rows zero through six.
The return value is row six's fourth coefficient, after all nine edges
and every fourth-coordinate terminal bound have succeeded. -/
noncomputable def candidate (x code : Nat) : Option Nat := do
  let q0 : Quad := ⟨7, 4, 9, x⟩
  let q1 ← step q0 0 (cut code 0)
  let q1 ← withPrefix q1 14 8 18
  let q2 ← step q1 1 (cut code 1)
  let q2 ← withPrefix q2 5 13 17
  let q3 ← step q2 0 (cut code 2)
  let q3 ← withPrefix q3 11 7 16
  let q4 ← step q3 1 (cut code 3)
  let q4 ← withPrefix q4 2 9 14
  let q5 ← step q4 0 (cut code 4)
  let q5 ← withPrefix q5 5 9 9
  let q6 ← step q5 0 (cut code 5)
  let q6 ← withPrefix q6 11 9 9
  let q7 ← step q6 1 (cut code 6)
  let q8 ← step q7 0 (cut code 7)
  let q9 ← step q8 0 (cut code 8)
  if q9.a ≤ 9 ∧ q9.b ≤ 9 ∧ q9.c ≤ 9 ∧ q9.d ≤ 9 then
    some q6.d
  else none

/-!
Private one-hop certificate DAG.
Each edge theorem reduces one literal step (and at most one prefix guard).
The continuation lemmas expose one Option.bind at a time; no closed theorem
reduces the complete nine-step candidate. The generator's finite graph is
not an assumption: its initial coverage, every edge, and terminal support
are all proved below.
-/

private def StartSupported (x : Nat) : Prop :=
  x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 9

private def EndSupported (u : Nat) : Prop :=
  u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9

private def hop0 (q : Quad) (b : Nat) : Option Quad :=
  (step q 0 b).bind (fun r => withPrefix r 14 8 18)

private def hop1 (q : Quad) (b : Nat) : Option Quad :=
  (step q 1 b).bind (fun r => withPrefix r 5 13 17)

private def hop2 (q : Quad) (b : Nat) : Option Quad :=
  (step q 0 b).bind (fun r => withPrefix r 11 7 16)

private def hop3 (q : Quad) (b : Nat) : Option Quad :=
  (step q 1 b).bind (fun r => withPrefix r 2 9 14)

private def hop4 (q : Quad) (b : Nat) : Option Quad :=
  (step q 0 b).bind (fun r => withPrefix r 5 9 9)

private def hop5 (q : Quad) (b : Nat) : Option Quad :=
  (step q 0 b).bind (fun r => withPrefix r 11 9 9)

private def hop6 (q : Quad) (b : Nat) : Option Quad :=
  step q 1 b

private def hop7 (q : Quad) (b : Nat) : Option Quad :=
  step q 0 b

private def hop8 (q : Quad) (b : Nat) : Option Quad :=
  step q 0 b

private def run9 (v : Nat) (q : Quad) : Option Nat :=
  if q.a ≤ 9 ∧ q.b ≤ 9 ∧ q.c ≤ 9 ∧ q.d ≤ 9 then some v else none

private def run8 (v : Nat) (q : Quad) (code : Nat) : Option Nat :=
  (hop8 q (cut code 8)).bind (fun r => run9 v r)

private def run7 (v : Nat) (q : Quad) (code : Nat) : Option Nat :=
  (hop7 q (cut code 7)).bind (fun r => run8 v r code)

private def run6 (v : Nat) (q : Quad) (code : Nat) : Option Nat :=
  (hop6 q (cut code 6)).bind (fun r => run7 v r code)

private def run5 (q : Quad) (code : Nat) : Option Nat :=
  (hop5 q (cut code 5)).bind (fun r => run6 r.d r code)

private def run4 (q : Quad) (code : Nat) : Option Nat :=
  (hop4 q (cut code 4)).bind (fun r => run5 r code)

private def run3 (q : Quad) (code : Nat) : Option Nat :=
  (hop3 q (cut code 3)).bind (fun r => run4 r code)

private def run2 (q : Quad) (code : Nat) : Option Nat :=
  (hop2 q (cut code 2)).bind (fun r => run3 r code)

private def run1 (q : Quad) (code : Nat) : Option Nat :=
  (hop1 q (cut code 1)).bind (fun r => run2 r code)

private def run0 (q : Quad) (code : Nat) : Option Nat :=
  (hop0 q (cut code 0)).bind (fun r => run1 r code)

private theorem candidate_runs (x code : Nat) :
    candidate x code = run0 ⟨7, 4, 9, x⟩ code := by
  simp only [candidate, run0, run1, run2, run3, run4, run5, run6, run7, run8, run9,
    hop0, hop1, hop2, hop3, hop4, hop5, hop6, hop7, hop8, Option.bind_assoc]
  rfl

private theorem cut_binary (code i : Nat) :
    cut code i = 0 ∨ cut code i = 1 := by
  have hlt : cut code i < 2 := Nat.mod_lt _ (by decide)
  omega

private inductive Head0 : Nat → Quad → Prop where
  | n000 : Head0 0 ⟨7, 4, 9, 0⟩
  | n001 : Head0 1 ⟨7, 4, 9, 1⟩
  | n002 : Head0 2 ⟨7, 4, 9, 2⟩
  | n003 : Head0 3 ⟨7, 4, 9, 3⟩
  | n004 : Head0 4 ⟨7, 4, 9, 4⟩
  | n005 : Head0 5 ⟨7, 4, 9, 5⟩
  | n006 : Head0 6 ⟨7, 4, 9, 6⟩
  | n007 : Head0 7 ⟨7, 4, 9, 7⟩
  | n008 : Head0 8 ⟨7, 4, 9, 8⟩
  | n009 : Head0 9 ⟨7, 4, 9, 9⟩
  | n010 : Head0 10 ⟨7, 4, 9, 10⟩
  | n011 : Head0 11 ⟨7, 4, 9, 11⟩
  | n012 : Head0 12 ⟨7, 4, 9, 12⟩
  | n013 : Head0 13 ⟨7, 4, 9, 13⟩
  | n014 : Head0 14 ⟨7, 4, 9, 14⟩
  | n015 : Head0 15 ⟨7, 4, 9, 15⟩
  | n016 : Head0 16 ⟨7, 4, 9, 16⟩
  | n017 : Head0 17 ⟨7, 4, 9, 17⟩
  | n018 : Head0 18 ⟨7, 4, 9, 18⟩

private inductive Head1 : Nat → Quad → Prop where
  | n000 : Head1 0 ⟨14, 8, 18, 0⟩
  | n001 : Head1 0 ⟨14, 8, 18, 1⟩
  | n002 : Head1 1 ⟨14, 8, 18, 2⟩
  | n003 : Head1 1 ⟨14, 8, 18, 3⟩
  | n004 : Head1 2 ⟨14, 8, 18, 4⟩
  | n005 : Head1 2 ⟨14, 8, 18, 5⟩
  | n006 : Head1 3 ⟨14, 8, 18, 6⟩
  | n007 : Head1 3 ⟨14, 8, 18, 7⟩
  | n008 : Head1 4 ⟨14, 8, 18, 8⟩
  | n009 : Head1 4 ⟨14, 8, 18, 9⟩
  | n010 : Head1 5 ⟨14, 8, 18, 10⟩
  | n011 : Head1 5 ⟨14, 8, 18, 11⟩
  | n012 : Head1 6 ⟨14, 8, 18, 12⟩
  | n013 : Head1 6 ⟨14, 8, 18, 13⟩
  | n014 : Head1 7 ⟨14, 8, 18, 14⟩
  | n015 : Head1 7 ⟨14, 8, 18, 15⟩
  | n016 : Head1 8 ⟨14, 8, 18, 16⟩
  | n017 : Head1 8 ⟨14, 8, 18, 17⟩
  | n018 : Head1 9 ⟨14, 8, 18, 18⟩

private inductive Head2 : Nat → Quad → Prop where
  | n000 : Head2 0 ⟨5, 13, 17, 9⟩
  | n001 : Head2 0 ⟨5, 13, 17, 10⟩
  | n002 : Head2 1 ⟨5, 13, 17, 11⟩
  | n003 : Head2 1 ⟨5, 13, 17, 12⟩
  | n004 : Head2 2 ⟨5, 13, 17, 13⟩
  | n005 : Head2 2 ⟨5, 13, 17, 14⟩
  | n006 : Head2 3 ⟨5, 13, 17, 15⟩
  | n007 : Head2 3 ⟨5, 13, 17, 16⟩
  | n008 : Head2 4 ⟨5, 13, 17, 17⟩
  | n009 : Head2 4 ⟨5, 13, 17, 8⟩
  | n010 : Head2 4 ⟨5, 13, 17, 9⟩
  | n011 : Head2 5 ⟨5, 13, 17, 10⟩
  | n012 : Head2 5 ⟨5, 13, 17, 11⟩
  | n013 : Head2 6 ⟨5, 13, 17, 12⟩
  | n014 : Head2 6 ⟨5, 13, 17, 13⟩
  | n015 : Head2 7 ⟨5, 13, 17, 14⟩
  | n016 : Head2 7 ⟨5, 13, 17, 15⟩
  | n017 : Head2 8 ⟨5, 13, 17, 16⟩
  | n018 : Head2 8 ⟨5, 13, 17, 17⟩
  | n019 : Head2 9 ⟨5, 13, 17, 18⟩

private inductive Head3 : Nat → Quad → Prop where
  | n000 : Head3 0 ⟨11, 7, 16, 0⟩
  | n001 : Head3 0 ⟨11, 7, 16, 1⟩
  | n002 : Head3 0 ⟨11, 7, 16, 2⟩
  | n003 : Head3 1 ⟨11, 7, 16, 3⟩
  | n004 : Head3 1 ⟨11, 7, 16, 4⟩
  | n005 : Head3 1 ⟨11, 7, 16, 5⟩
  | n006 : Head3 1 ⟨11, 7, 16, 6⟩
  | n007 : Head3 2 ⟨11, 7, 16, 7⟩
  | n008 : Head3 2 ⟨11, 7, 16, 8⟩
  | n009 : Head3 2 ⟨11, 7, 16, 9⟩
  | n010 : Head3 2 ⟨11, 7, 16, 10⟩
  | n011 : Head3 3 ⟨11, 7, 16, 11⟩
  | n012 : Head3 3 ⟨11, 7, 16, 12⟩
  | n013 : Head3 3 ⟨11, 7, 16, 13⟩
  | n014 : Head3 3 ⟨11, 7, 16, 14⟩
  | n015 : Head3 4 ⟨11, 7, 16, 15⟩
  | n016 : Head3 4 ⟨11, 7, 16, 16⟩
  | n017 : Head3 4 ⟨11, 7, 16, 0⟩
  | n018 : Head3 5 ⟨11, 7, 16, 1⟩
  | n019 : Head3 5 ⟨11, 7, 16, 2⟩
  | n020 : Head3 5 ⟨11, 7, 16, 3⟩
  | n021 : Head3 5 ⟨11, 7, 16, 4⟩
  | n022 : Head3 6 ⟨11, 7, 16, 5⟩
  | n023 : Head3 6 ⟨11, 7, 16, 6⟩
  | n024 : Head3 6 ⟨11, 7, 16, 7⟩
  | n025 : Head3 6 ⟨11, 7, 16, 8⟩
  | n026 : Head3 7 ⟨11, 7, 16, 9⟩
  | n027 : Head3 7 ⟨11, 7, 16, 10⟩
  | n028 : Head3 7 ⟨11, 7, 16, 11⟩
  | n029 : Head3 7 ⟨11, 7, 16, 12⟩
  | n030 : Head3 8 ⟨11, 7, 16, 13⟩
  | n031 : Head3 8 ⟨11, 7, 16, 14⟩
  | n032 : Head3 8 ⟨11, 7, 16, 15⟩
  | n033 : Head3 8 ⟨11, 7, 16, 16⟩
  | n034 : Head3 9 ⟨11, 7, 16, 17⟩
  | n035 : Head3 9 ⟨11, 7, 16, 18⟩

private inductive Head4 : Nat → Quad → Prop where
  | n000 : Head4 0 ⟨2, 9, 14, 7⟩
  | n001 : Head4 0 ⟨2, 9, 14, 8⟩
  | n002 : Head4 0 ⟨2, 9, 14, 9⟩
  | n003 : Head4 1 ⟨2, 9, 14, 10⟩
  | n004 : Head4 1 ⟨2, 9, 14, 11⟩
  | n005 : Head4 1 ⟨2, 9, 14, 12⟩
  | n006 : Head4 1 ⟨2, 9, 14, 13⟩
  | n007 : Head4 2 ⟨2, 9, 14, 14⟩
  | n008 : Head4 2 ⟨2, 9, 14, 15⟩
  | n009 : Head4 2 ⟨2, 9, 14, 6⟩
  | n010 : Head4 2 ⟨2, 9, 14, 7⟩
  | n011 : Head4 2 ⟨2, 9, 14, 8⟩
  | n012 : Head4 3 ⟨2, 9, 14, 9⟩
  | n013 : Head4 3 ⟨2, 9, 14, 10⟩
  | n014 : Head4 3 ⟨2, 9, 14, 11⟩
  | n015 : Head4 3 ⟨2, 9, 14, 12⟩
  | n016 : Head4 4 ⟨2, 9, 14, 13⟩
  | n017 : Head4 4 ⟨2, 9, 14, 14⟩
  | n018 : Head4 4 ⟨2, 9, 14, 7⟩
  | n019 : Head4 5 ⟨2, 9, 14, 8⟩
  | n020 : Head4 5 ⟨2, 9, 14, 9⟩
  | n021 : Head4 5 ⟨2, 9, 14, 10⟩
  | n022 : Head4 5 ⟨2, 9, 14, 11⟩
  | n023 : Head4 6 ⟨2, 9, 14, 12⟩
  | n024 : Head4 6 ⟨2, 9, 14, 13⟩
  | n025 : Head4 6 ⟨2, 9, 14, 14⟩
  | n026 : Head4 6 ⟨2, 9, 14, 15⟩
  | n027 : Head4 7 ⟨2, 9, 14, 6⟩
  | n028 : Head4 7 ⟨2, 9, 14, 7⟩
  | n029 : Head4 7 ⟨2, 9, 14, 8⟩
  | n030 : Head4 7 ⟨2, 9, 14, 9⟩
  | n031 : Head4 7 ⟨2, 9, 14, 10⟩
  | n032 : Head4 8 ⟨2, 9, 14, 11⟩
  | n033 : Head4 8 ⟨2, 9, 14, 12⟩
  | n034 : Head4 8 ⟨2, 9, 14, 13⟩
  | n035 : Head4 8 ⟨2, 9, 14, 14⟩
  | n036 : Head4 9 ⟨2, 9, 14, 15⟩
  | n037 : Head4 9 ⟨2, 9, 14, 16⟩

private inductive Head5 : Nat → Quad → Prop where
  | n000 : Head5 0 ⟨5, 9, 9, 0⟩
  | n001 : Head5 1 ⟨5, 9, 9, 1⟩
  | n002 : Head5 1 ⟨5, 9, 9, 2⟩
  | n003 : Head5 1 ⟨5, 9, 9, 3⟩
  | n004 : Head5 1 ⟨5, 9, 9, 4⟩
  | n005 : Head5 1 ⟨5, 9, 9, 5⟩
  | n006 : Head5 1 ⟨5, 9, 9, 6⟩
  | n007 : Head5 1 ⟨5, 9, 9, 7⟩
  | n008 : Head5 1 ⟨5, 9, 9, 8⟩
  | n009 : Head5 2 ⟨5, 9, 9, 9⟩
  | n010 : Head5 2 ⟨5, 9, 9, 10⟩
  | n011 : Head5 2 ⟨5, 9, 9, 11⟩
  | n012 : Head5 2 ⟨5, 9, 9, 12⟩
  | n013 : Head5 3 ⟨5, 9, 9, 0⟩
  | n014 : Head5 3 ⟨5, 9, 9, 1⟩
  | n015 : Head5 3 ⟨5, 9, 9, 2⟩
  | n016 : Head5 3 ⟨5, 9, 9, 3⟩
  | n017 : Head5 3 ⟨5, 9, 9, 4⟩
  | n018 : Head5 3 ⟨5, 9, 9, 5⟩
  | n019 : Head5 3 ⟨5, 9, 9, 6⟩
  | n020 : Head5 4 ⟨5, 9, 9, 7⟩
  | n021 : Head5 4 ⟨5, 9, 9, 8⟩
  | n022 : Head5 4 ⟨5, 9, 9, 9⟩
  | n023 : Head5 4 ⟨5, 9, 9, 10⟩
  | n024 : Head5 5 ⟨5, 9, 9, 0⟩
  | n025 : Head5 5 ⟨5, 9, 9, 1⟩
  | n026 : Head5 5 ⟨5, 9, 9, 2⟩
  | n027 : Head5 5 ⟨5, 9, 9, 3⟩
  | n028 : Head5 5 ⟨5, 9, 9, 4⟩
  | n029 : Head5 6 ⟨5, 9, 9, 5⟩
  | n030 : Head5 6 ⟨5, 9, 9, 6⟩
  | n031 : Head5 6 ⟨5, 9, 9, 7⟩
  | n032 : Head5 6 ⟨5, 9, 9, 8⟩
  | n033 : Head5 6 ⟨5, 9, 9, 9⟩
  | n034 : Head5 6 ⟨5, 9, 9, 10⟩
  | n035 : Head5 6 ⟨5, 9, 9, 11⟩
  | n036 : Head5 6 ⟨5, 9, 9, 12⟩
  | n037 : Head5 7 ⟨5, 9, 9, 0⟩
  | n038 : Head5 7 ⟨5, 9, 9, 1⟩
  | n039 : Head5 7 ⟨5, 9, 9, 2⟩
  | n040 : Head5 8 ⟨5, 9, 9, 3⟩
  | n041 : Head5 8 ⟨5, 9, 9, 4⟩
  | n042 : Head5 8 ⟨5, 9, 9, 5⟩
  | n043 : Head5 8 ⟨5, 9, 9, 6⟩
  | n044 : Head5 8 ⟨5, 9, 9, 7⟩
  | n045 : Head5 8 ⟨5, 9, 9, 8⟩
  | n046 : Head5 8 ⟨5, 9, 9, 9⟩
  | n047 : Head5 8 ⟨5, 9, 9, 10⟩
  | n048 : Head5 9 ⟨5, 9, 9, 11⟩
  | n049 : Head5 9 ⟨5, 9, 9, 12⟩
  | n050 : Head5 9 ⟨5, 9, 9, 13⟩
  | n051 : Head5 9 ⟨5, 9, 9, 14⟩

private inductive Head6 : Nat → Quad → Prop where
  | n000 : Head6 2 ⟨11, 9, 9, 9⟩
  | n001 : Head6 2 ⟨11, 9, 9, 0⟩
  | n002 : Head6 2 ⟨11, 9, 9, 1⟩
  | n003 : Head6 2 ⟨11, 9, 9, 2⟩
  | n004 : Head6 2 ⟨11, 9, 9, 3⟩
  | n005 : Head6 2 ⟨11, 9, 9, 4⟩
  | n006 : Head6 2 ⟨11, 9, 9, 5⟩
  | n007 : Head6 4 ⟨11, 9, 9, 9⟩
  | n008 : Head6 4 ⟨11, 9, 9, 0⟩
  | n009 : Head6 4 ⟨11, 9, 9, 1⟩
  | n010 : Head6 6 ⟨11, 9, 9, 9⟩
  | n011 : Head6 6 ⟨11, 9, 9, 0⟩
  | n012 : Head6 6 ⟨11, 9, 9, 1⟩
  | n013 : Head6 6 ⟨11, 9, 9, 2⟩
  | n014 : Head6 6 ⟨11, 9, 9, 3⟩
  | n015 : Head6 6 ⟨11, 9, 9, 4⟩
  | n016 : Head6 6 ⟨11, 9, 9, 5⟩
  | n017 : Head6 8 ⟨11, 9, 9, 9⟩
  | n018 : Head6 8 ⟨11, 9, 9, 0⟩
  | n019 : Head6 8 ⟨11, 9, 9, 1⟩
  | n020 : Head6 9 ⟨11, 9, 9, 2⟩
  | n021 : Head6 9 ⟨11, 9, 9, 3⟩
  | n022 : Head6 9 ⟨11, 9, 9, 4⟩
  | n023 : Head6 9 ⟨11, 9, 9, 5⟩
  | n024 : Head6 9 ⟨11, 9, 9, 6⟩
  | n025 : Head6 9 ⟨11, 9, 9, 7⟩
  | n026 : Head6 9 ⟨11, 9, 9, 8⟩
  | n027 : Head6 9 ⟨11, 9, 9, 9⟩

private inductive Tail6 : Nat → Quad → Prop where
  | n000 : Tail6 9 ⟨11, 9, 9, 9⟩
  | n001 : Tail6 0 ⟨11, 9, 9, 0⟩
  | n002 : Tail6 1 ⟨11, 9, 9, 1⟩
  | n003 : Tail6 2 ⟨11, 9, 9, 2⟩
  | n004 : Tail6 3 ⟨11, 9, 9, 3⟩
  | n005 : Tail6 4 ⟨11, 9, 9, 4⟩
  | n006 : Tail6 5 ⟨11, 9, 9, 5⟩
  | n007 : Tail6 6 ⟨11, 9, 9, 6⟩
  | n008 : Tail6 7 ⟨11, 9, 9, 7⟩
  | n009 : Tail6 8 ⟨11, 9, 9, 8⟩

private inductive Tail7 : Nat → Quad → Prop where
  | n000 : Tail7 9 ⟨2, 1, 9, 9⟩
  | n001 : Tail7 9 ⟨2, 2, 0, 0⟩
  | n002 : Tail7 0 ⟨2, 1, 9, 10⟩
  | n003 : Tail7 1 ⟨2, 1, 9, 11⟩
  | n004 : Tail7 2 ⟨2, 1, 9, 12⟩
  | n005 : Tail7 3 ⟨2, 1, 9, 13⟩
  | n006 : Tail7 4 ⟨2, 1, 9, 14⟩
  | n007 : Tail7 5 ⟨2, 1, 9, 15⟩
  | n008 : Tail7 6 ⟨2, 1, 9, 16⟩
  | n009 : Tail7 7 ⟨2, 1, 9, 17⟩
  | n010 : Tail7 8 ⟨2, 1, 9, 18⟩

private inductive Tail8 : Nat → Quad → Prop where
  | n000 : Tail8 9 ⟨4, 2, 18, 18⟩
  | n001 : Tail8 9 ⟨4, 3, 9, 9⟩
  | n002 : Tail8 9 ⟨4, 4, 0, 0⟩
  | n003 : Tail8 9 ⟨4, 4, 0, 1⟩
  | n004 : Tail8 0 ⟨4, 3, 9, 0⟩
  | n005 : Tail8 0 ⟨4, 3, 9, 1⟩
  | n006 : Tail8 1 ⟨4, 3, 9, 2⟩
  | n007 : Tail8 1 ⟨4, 3, 9, 3⟩
  | n008 : Tail8 2 ⟨4, 3, 9, 4⟩
  | n009 : Tail8 2 ⟨4, 3, 9, 5⟩
  | n010 : Tail8 3 ⟨4, 3, 9, 6⟩
  | n011 : Tail8 3 ⟨4, 3, 9, 7⟩
  | n012 : Tail8 4 ⟨4, 3, 9, 8⟩
  | n013 : Tail8 4 ⟨4, 3, 9, 9⟩
  | n014 : Tail8 5 ⟨4, 3, 9, 10⟩
  | n015 : Tail8 5 ⟨4, 3, 9, 11⟩
  | n016 : Tail8 6 ⟨4, 3, 9, 12⟩
  | n017 : Tail8 6 ⟨4, 3, 9, 13⟩
  | n018 : Tail8 7 ⟨4, 3, 9, 14⟩
  | n019 : Tail8 7 ⟨4, 3, 9, 15⟩
  | n020 : Tail8 8 ⟨4, 3, 9, 16⟩
  | n021 : Tail8 8 ⟨4, 3, 9, 17⟩

private inductive Tail9 : Nat → Quad → Prop where
  | n000 : Tail9 9 ⟨8, 5, 17, 17⟩
  | n001 : Tail9 9 ⟨8, 5, 17, 18⟩
  | n002 : Tail9 9 ⟨8, 6, 18, 18⟩
  | n003 : Tail9 9 ⟨8, 7, 9, 9⟩
  | n004 : Tail9 9 ⟨8, 8, 0, 0⟩
  | n005 : Tail9 9 ⟨8, 8, 0, 1⟩
  | n006 : Tail9 9 ⟨8, 8, 0, 2⟩
  | n007 : Tail9 9 ⟨8, 8, 0, 3⟩
  | n008 : Tail9 0 ⟨8, 6, 18, 0⟩
  | n009 : Tail9 0 ⟨8, 6, 18, 1⟩
  | n010 : Tail9 0 ⟨8, 6, 18, 2⟩
  | n011 : Tail9 0 ⟨8, 6, 18, 3⟩
  | n012 : Tail9 1 ⟨8, 6, 18, 4⟩
  | n013 : Tail9 1 ⟨8, 6, 18, 5⟩
  | n014 : Tail9 1 ⟨8, 6, 18, 6⟩
  | n015 : Tail9 1 ⟨8, 6, 18, 7⟩
  | n016 : Tail9 2 ⟨8, 6, 18, 8⟩
  | n017 : Tail9 2 ⟨8, 6, 18, 9⟩
  | n018 : Tail9 2 ⟨8, 6, 18, 10⟩
  | n019 : Tail9 2 ⟨8, 6, 18, 11⟩
  | n020 : Tail9 3 ⟨8, 6, 18, 12⟩
  | n021 : Tail9 3 ⟨8, 6, 18, 13⟩
  | n022 : Tail9 3 ⟨8, 6, 18, 14⟩
  | n023 : Tail9 3 ⟨8, 6, 18, 15⟩
  | n024 : Tail9 4 ⟨8, 6, 18, 16⟩
  | n025 : Tail9 4 ⟨8, 6, 18, 17⟩
  | n026 : Tail9 4 ⟨8, 6, 18, 18⟩
  | n027 : Tail9 4 ⟨8, 7, 9, 9⟩
  | n028 : Tail9 5 ⟨8, 7, 9, 0⟩
  | n029 : Tail9 5 ⟨8, 7, 9, 1⟩
  | n030 : Tail9 5 ⟨8, 7, 9, 2⟩
  | n031 : Tail9 5 ⟨8, 7, 9, 3⟩
  | n032 : Tail9 6 ⟨8, 7, 9, 4⟩
  | n033 : Tail9 6 ⟨8, 7, 9, 5⟩
  | n034 : Tail9 6 ⟨8, 7, 9, 6⟩
  | n035 : Tail9 6 ⟨8, 7, 9, 7⟩
  | n036 : Tail9 7 ⟨8, 7, 9, 8⟩
  | n037 : Tail9 7 ⟨8, 7, 9, 9⟩
  | n038 : Tail9 7 ⟨8, 7, 9, 10⟩
  | n039 : Tail9 7 ⟨8, 7, 9, 11⟩
  | n040 : Tail9 8 ⟨8, 7, 9, 12⟩
  | n041 : Tail9 8 ⟨8, 7, 9, 13⟩
  | n042 : Tail9 8 ⟨8, 7, 9, 14⟩
  | n043 : Tail9 8 ⟨8, 7, 9, 15⟩

private theorem edge0_000 :
    hop0 ⟨7, 4, 9, 0⟩ 0 = some ⟨14, 8, 18, 0⟩ := by
  rfl

private theorem edge0_001 :
    hop0 ⟨7, 4, 9, 0⟩ 1 = some ⟨14, 8, 18, 1⟩ := by
  rfl

private theorem edge0_002 :
    hop0 ⟨7, 4, 9, 1⟩ 0 = some ⟨14, 8, 18, 2⟩ := by
  rfl

private theorem edge0_003 :
    hop0 ⟨7, 4, 9, 1⟩ 1 = some ⟨14, 8, 18, 3⟩ := by
  rfl

private theorem edge0_004 :
    hop0 ⟨7, 4, 9, 2⟩ 0 = some ⟨14, 8, 18, 4⟩ := by
  rfl

private theorem edge0_005 :
    hop0 ⟨7, 4, 9, 2⟩ 1 = some ⟨14, 8, 18, 5⟩ := by
  rfl

private theorem edge0_006 :
    hop0 ⟨7, 4, 9, 3⟩ 0 = some ⟨14, 8, 18, 6⟩ := by
  rfl

private theorem edge0_007 :
    hop0 ⟨7, 4, 9, 3⟩ 1 = some ⟨14, 8, 18, 7⟩ := by
  rfl

private theorem edge0_008 :
    hop0 ⟨7, 4, 9, 4⟩ 0 = some ⟨14, 8, 18, 8⟩ := by
  rfl

private theorem edge0_009 :
    hop0 ⟨7, 4, 9, 4⟩ 1 = some ⟨14, 8, 18, 9⟩ := by
  rfl

private theorem edge0_010 :
    hop0 ⟨7, 4, 9, 5⟩ 0 = some ⟨14, 8, 18, 10⟩ := by
  rfl

private theorem edge0_011 :
    hop0 ⟨7, 4, 9, 5⟩ 1 = some ⟨14, 8, 18, 11⟩ := by
  rfl

private theorem edge0_012 :
    hop0 ⟨7, 4, 9, 6⟩ 0 = some ⟨14, 8, 18, 12⟩ := by
  rfl

private theorem edge0_013 :
    hop0 ⟨7, 4, 9, 6⟩ 1 = some ⟨14, 8, 18, 13⟩ := by
  rfl

private theorem edge0_014 :
    hop0 ⟨7, 4, 9, 7⟩ 0 = some ⟨14, 8, 18, 14⟩ := by
  rfl

private theorem edge0_015 :
    hop0 ⟨7, 4, 9, 7⟩ 1 = some ⟨14, 8, 18, 15⟩ := by
  rfl

private theorem edge0_016 :
    hop0 ⟨7, 4, 9, 8⟩ 0 = some ⟨14, 8, 18, 16⟩ := by
  rfl

private theorem edge0_017 :
    hop0 ⟨7, 4, 9, 8⟩ 1 = some ⟨14, 8, 18, 17⟩ := by
  rfl

private theorem edge0_018 :
    hop0 ⟨7, 4, 9, 9⟩ 0 = some ⟨14, 8, 18, 18⟩ := by
  rfl

private theorem edge0_019 :
    hop0 ⟨7, 4, 9, 9⟩ 1 = none := by
  rfl

private theorem edge0_020 :
    hop0 ⟨7, 4, 9, 10⟩ 0 = none := by
  rfl

private theorem edge0_021 :
    hop0 ⟨7, 4, 9, 10⟩ 1 = none := by
  rfl

private theorem edge0_022 :
    hop0 ⟨7, 4, 9, 11⟩ 0 = none := by
  rfl

private theorem edge0_023 :
    hop0 ⟨7, 4, 9, 11⟩ 1 = none := by
  rfl

private theorem edge0_024 :
    hop0 ⟨7, 4, 9, 12⟩ 0 = none := by
  rfl

private theorem edge0_025 :
    hop0 ⟨7, 4, 9, 12⟩ 1 = none := by
  rfl

private theorem edge0_026 :
    hop0 ⟨7, 4, 9, 13⟩ 0 = none := by
  rfl

private theorem edge0_027 :
    hop0 ⟨7, 4, 9, 13⟩ 1 = none := by
  rfl

private theorem edge0_028 :
    hop0 ⟨7, 4, 9, 14⟩ 0 = none := by
  rfl

private theorem edge0_029 :
    hop0 ⟨7, 4, 9, 14⟩ 1 = none := by
  rfl

private theorem edge0_030 :
    hop0 ⟨7, 4, 9, 15⟩ 0 = none := by
  rfl

private theorem edge0_031 :
    hop0 ⟨7, 4, 9, 15⟩ 1 = none := by
  rfl

private theorem edge0_032 :
    hop0 ⟨7, 4, 9, 16⟩ 0 = none := by
  rfl

private theorem edge0_033 :
    hop0 ⟨7, 4, 9, 16⟩ 1 = none := by
  rfl

private theorem edge0_034 :
    hop0 ⟨7, 4, 9, 17⟩ 0 = none := by
  rfl

private theorem edge0_035 :
    hop0 ⟨7, 4, 9, 17⟩ 1 = none := by
  rfl

private theorem edge0_036 :
    hop0 ⟨7, 4, 9, 18⟩ 0 = none := by
  rfl

private theorem edge0_037 :
    hop0 ⟨7, 4, 9, 18⟩ 1 = none := by
  rfl

private theorem edge1_000 :
    hop1 ⟨14, 8, 18, 0⟩ 0 = some ⟨5, 13, 17, 9⟩ := by
  rfl

private theorem edge1_001 :
    hop1 ⟨14, 8, 18, 0⟩ 1 = some ⟨5, 13, 17, 9⟩ := by
  rfl

private theorem edge1_002 :
    hop1 ⟨14, 8, 18, 1⟩ 0 = some ⟨5, 13, 17, 10⟩ := by
  rfl

private theorem edge1_003 :
    hop1 ⟨14, 8, 18, 1⟩ 1 = some ⟨5, 13, 17, 10⟩ := by
  rfl

private theorem edge1_004 :
    hop1 ⟨14, 8, 18, 2⟩ 0 = some ⟨5, 13, 17, 11⟩ := by
  rfl

private theorem edge1_005 :
    hop1 ⟨14, 8, 18, 2⟩ 1 = some ⟨5, 13, 17, 11⟩ := by
  rfl

private theorem edge1_006 :
    hop1 ⟨14, 8, 18, 3⟩ 0 = some ⟨5, 13, 17, 12⟩ := by
  rfl

private theorem edge1_007 :
    hop1 ⟨14, 8, 18, 3⟩ 1 = some ⟨5, 13, 17, 12⟩ := by
  rfl

private theorem edge1_008 :
    hop1 ⟨14, 8, 18, 4⟩ 0 = some ⟨5, 13, 17, 13⟩ := by
  rfl

private theorem edge1_009 :
    hop1 ⟨14, 8, 18, 4⟩ 1 = some ⟨5, 13, 17, 13⟩ := by
  rfl

private theorem edge1_010 :
    hop1 ⟨14, 8, 18, 5⟩ 0 = some ⟨5, 13, 17, 14⟩ := by
  rfl

private theorem edge1_011 :
    hop1 ⟨14, 8, 18, 5⟩ 1 = some ⟨5, 13, 17, 14⟩ := by
  rfl

private theorem edge1_012 :
    hop1 ⟨14, 8, 18, 6⟩ 0 = some ⟨5, 13, 17, 15⟩ := by
  rfl

private theorem edge1_013 :
    hop1 ⟨14, 8, 18, 6⟩ 1 = some ⟨5, 13, 17, 15⟩ := by
  rfl

private theorem edge1_014 :
    hop1 ⟨14, 8, 18, 7⟩ 0 = some ⟨5, 13, 17, 16⟩ := by
  rfl

private theorem edge1_015 :
    hop1 ⟨14, 8, 18, 7⟩ 1 = some ⟨5, 13, 17, 16⟩ := by
  rfl

private theorem edge1_016 :
    hop1 ⟨14, 8, 18, 8⟩ 0 = some ⟨5, 13, 17, 17⟩ := by
  rfl

private theorem edge1_017 :
    hop1 ⟨14, 8, 18, 8⟩ 1 = some ⟨5, 13, 17, 17⟩ := by
  rfl

private theorem edge1_018 :
    hop1 ⟨14, 8, 18, 9⟩ 0 = some ⟨5, 13, 17, 8⟩ := by
  rfl

private theorem edge1_019 :
    hop1 ⟨14, 8, 18, 9⟩ 1 = some ⟨5, 13, 17, 9⟩ := by
  rfl

private theorem edge1_020 :
    hop1 ⟨14, 8, 18, 10⟩ 0 = some ⟨5, 13, 17, 10⟩ := by
  rfl

private theorem edge1_021 :
    hop1 ⟨14, 8, 18, 10⟩ 1 = some ⟨5, 13, 17, 10⟩ := by
  rfl

private theorem edge1_022 :
    hop1 ⟨14, 8, 18, 11⟩ 0 = some ⟨5, 13, 17, 11⟩ := by
  rfl

private theorem edge1_023 :
    hop1 ⟨14, 8, 18, 11⟩ 1 = some ⟨5, 13, 17, 11⟩ := by
  rfl

private theorem edge1_024 :
    hop1 ⟨14, 8, 18, 12⟩ 0 = some ⟨5, 13, 17, 12⟩ := by
  rfl

private theorem edge1_025 :
    hop1 ⟨14, 8, 18, 12⟩ 1 = some ⟨5, 13, 17, 12⟩ := by
  rfl

private theorem edge1_026 :
    hop1 ⟨14, 8, 18, 13⟩ 0 = some ⟨5, 13, 17, 13⟩ := by
  rfl

private theorem edge1_027 :
    hop1 ⟨14, 8, 18, 13⟩ 1 = some ⟨5, 13, 17, 13⟩ := by
  rfl

private theorem edge1_028 :
    hop1 ⟨14, 8, 18, 14⟩ 0 = some ⟨5, 13, 17, 14⟩ := by
  rfl

private theorem edge1_029 :
    hop1 ⟨14, 8, 18, 14⟩ 1 = some ⟨5, 13, 17, 14⟩ := by
  rfl

private theorem edge1_030 :
    hop1 ⟨14, 8, 18, 15⟩ 0 = some ⟨5, 13, 17, 15⟩ := by
  rfl

private theorem edge1_031 :
    hop1 ⟨14, 8, 18, 15⟩ 1 = some ⟨5, 13, 17, 15⟩ := by
  rfl

private theorem edge1_032 :
    hop1 ⟨14, 8, 18, 16⟩ 0 = some ⟨5, 13, 17, 16⟩ := by
  rfl

private theorem edge1_033 :
    hop1 ⟨14, 8, 18, 16⟩ 1 = some ⟨5, 13, 17, 16⟩ := by
  rfl

private theorem edge1_034 :
    hop1 ⟨14, 8, 18, 17⟩ 0 = some ⟨5, 13, 17, 17⟩ := by
  rfl

private theorem edge1_035 :
    hop1 ⟨14, 8, 18, 17⟩ 1 = some ⟨5, 13, 17, 17⟩ := by
  rfl

private theorem edge1_036 :
    hop1 ⟨14, 8, 18, 18⟩ 0 = some ⟨5, 13, 17, 18⟩ := by
  rfl

private theorem edge1_037 :
    hop1 ⟨14, 8, 18, 18⟩ 1 = some ⟨5, 13, 17, 18⟩ := by
  rfl

private theorem edge2_000 :
    hop2 ⟨5, 13, 17, 9⟩ 0 = none := by
  rfl

private theorem edge2_001 :
    hop2 ⟨5, 13, 17, 9⟩ 1 = some ⟨11, 7, 16, 0⟩ := by
  rfl

private theorem edge2_002 :
    hop2 ⟨5, 13, 17, 10⟩ 0 = some ⟨11, 7, 16, 1⟩ := by
  rfl

private theorem edge2_003 :
    hop2 ⟨5, 13, 17, 10⟩ 1 = some ⟨11, 7, 16, 2⟩ := by
  rfl

private theorem edge2_004 :
    hop2 ⟨5, 13, 17, 11⟩ 0 = some ⟨11, 7, 16, 3⟩ := by
  rfl

private theorem edge2_005 :
    hop2 ⟨5, 13, 17, 11⟩ 1 = some ⟨11, 7, 16, 4⟩ := by
  rfl

private theorem edge2_006 :
    hop2 ⟨5, 13, 17, 12⟩ 0 = some ⟨11, 7, 16, 5⟩ := by
  rfl

private theorem edge2_007 :
    hop2 ⟨5, 13, 17, 12⟩ 1 = some ⟨11, 7, 16, 6⟩ := by
  rfl

private theorem edge2_008 :
    hop2 ⟨5, 13, 17, 13⟩ 0 = some ⟨11, 7, 16, 7⟩ := by
  rfl

private theorem edge2_009 :
    hop2 ⟨5, 13, 17, 13⟩ 1 = some ⟨11, 7, 16, 8⟩ := by
  rfl

private theorem edge2_010 :
    hop2 ⟨5, 13, 17, 14⟩ 0 = some ⟨11, 7, 16, 9⟩ := by
  rfl

private theorem edge2_011 :
    hop2 ⟨5, 13, 17, 14⟩ 1 = some ⟨11, 7, 16, 10⟩ := by
  rfl

private theorem edge2_012 :
    hop2 ⟨5, 13, 17, 15⟩ 0 = some ⟨11, 7, 16, 11⟩ := by
  rfl

private theorem edge2_013 :
    hop2 ⟨5, 13, 17, 15⟩ 1 = some ⟨11, 7, 16, 12⟩ := by
  rfl

private theorem edge2_014 :
    hop2 ⟨5, 13, 17, 16⟩ 0 = some ⟨11, 7, 16, 13⟩ := by
  rfl

private theorem edge2_015 :
    hop2 ⟨5, 13, 17, 16⟩ 1 = some ⟨11, 7, 16, 14⟩ := by
  rfl

private theorem edge2_016 :
    hop2 ⟨5, 13, 17, 17⟩ 0 = some ⟨11, 7, 16, 15⟩ := by
  rfl

private theorem edge2_017 :
    hop2 ⟨5, 13, 17, 17⟩ 1 = some ⟨11, 7, 16, 16⟩ := by
  rfl

private theorem edge2_018 :
    hop2 ⟨5, 13, 17, 8⟩ 0 = none := by
  rfl

private theorem edge2_019 :
    hop2 ⟨5, 13, 17, 8⟩ 1 = none := by
  rfl

private theorem edge2_020 :
    hop2 ⟨5, 13, 17, 18⟩ 0 = some ⟨11, 7, 16, 17⟩ := by
  rfl

private theorem edge2_021 :
    hop2 ⟨5, 13, 17, 18⟩ 1 = some ⟨11, 7, 16, 18⟩ := by
  rfl

private theorem edge3_000 :
    hop3 ⟨11, 7, 16, 0⟩ 0 = some ⟨2, 9, 14, 7⟩ := by
  rfl

private theorem edge3_001 :
    hop3 ⟨11, 7, 16, 0⟩ 1 = some ⟨2, 9, 14, 7⟩ := by
  rfl

private theorem edge3_002 :
    hop3 ⟨11, 7, 16, 1⟩ 0 = some ⟨2, 9, 14, 8⟩ := by
  rfl

private theorem edge3_003 :
    hop3 ⟨11, 7, 16, 1⟩ 1 = some ⟨2, 9, 14, 8⟩ := by
  rfl

private theorem edge3_004 :
    hop3 ⟨11, 7, 16, 2⟩ 0 = some ⟨2, 9, 14, 9⟩ := by
  rfl

private theorem edge3_005 :
    hop3 ⟨11, 7, 16, 2⟩ 1 = some ⟨2, 9, 14, 9⟩ := by
  rfl

private theorem edge3_006 :
    hop3 ⟨11, 7, 16, 3⟩ 0 = some ⟨2, 9, 14, 10⟩ := by
  rfl

private theorem edge3_007 :
    hop3 ⟨11, 7, 16, 3⟩ 1 = some ⟨2, 9, 14, 10⟩ := by
  rfl

private theorem edge3_008 :
    hop3 ⟨11, 7, 16, 4⟩ 0 = some ⟨2, 9, 14, 11⟩ := by
  rfl

private theorem edge3_009 :
    hop3 ⟨11, 7, 16, 4⟩ 1 = some ⟨2, 9, 14, 11⟩ := by
  rfl

private theorem edge3_010 :
    hop3 ⟨11, 7, 16, 5⟩ 0 = some ⟨2, 9, 14, 12⟩ := by
  rfl

private theorem edge3_011 :
    hop3 ⟨11, 7, 16, 5⟩ 1 = some ⟨2, 9, 14, 12⟩ := by
  rfl

private theorem edge3_012 :
    hop3 ⟨11, 7, 16, 6⟩ 0 = some ⟨2, 9, 14, 13⟩ := by
  rfl

private theorem edge3_013 :
    hop3 ⟨11, 7, 16, 6⟩ 1 = some ⟨2, 9, 14, 13⟩ := by
  rfl

private theorem edge3_014 :
    hop3 ⟨11, 7, 16, 7⟩ 0 = some ⟨2, 9, 14, 14⟩ := by
  rfl

private theorem edge3_015 :
    hop3 ⟨11, 7, 16, 7⟩ 1 = some ⟨2, 9, 14, 14⟩ := by
  rfl

private theorem edge3_016 :
    hop3 ⟨11, 7, 16, 8⟩ 0 = some ⟨2, 9, 14, 15⟩ := by
  rfl

private theorem edge3_017 :
    hop3 ⟨11, 7, 16, 8⟩ 1 = some ⟨2, 9, 14, 15⟩ := by
  rfl

private theorem edge3_018 :
    hop3 ⟨11, 7, 16, 9⟩ 0 = some ⟨2, 9, 14, 6⟩ := by
  rfl

private theorem edge3_019 :
    hop3 ⟨11, 7, 16, 9⟩ 1 = some ⟨2, 9, 14, 7⟩ := by
  rfl

private theorem edge3_020 :
    hop3 ⟨11, 7, 16, 10⟩ 0 = some ⟨2, 9, 14, 8⟩ := by
  rfl

private theorem edge3_021 :
    hop3 ⟨11, 7, 16, 10⟩ 1 = some ⟨2, 9, 14, 8⟩ := by
  rfl

private theorem edge3_022 :
    hop3 ⟨11, 7, 16, 11⟩ 0 = some ⟨2, 9, 14, 9⟩ := by
  rfl

private theorem edge3_023 :
    hop3 ⟨11, 7, 16, 11⟩ 1 = some ⟨2, 9, 14, 9⟩ := by
  rfl

private theorem edge3_024 :
    hop3 ⟨11, 7, 16, 12⟩ 0 = some ⟨2, 9, 14, 10⟩ := by
  rfl

private theorem edge3_025 :
    hop3 ⟨11, 7, 16, 12⟩ 1 = some ⟨2, 9, 14, 10⟩ := by
  rfl

private theorem edge3_026 :
    hop3 ⟨11, 7, 16, 13⟩ 0 = some ⟨2, 9, 14, 11⟩ := by
  rfl

private theorem edge3_027 :
    hop3 ⟨11, 7, 16, 13⟩ 1 = some ⟨2, 9, 14, 11⟩ := by
  rfl

private theorem edge3_028 :
    hop3 ⟨11, 7, 16, 14⟩ 0 = some ⟨2, 9, 14, 12⟩ := by
  rfl

private theorem edge3_029 :
    hop3 ⟨11, 7, 16, 14⟩ 1 = some ⟨2, 9, 14, 12⟩ := by
  rfl

private theorem edge3_030 :
    hop3 ⟨11, 7, 16, 15⟩ 0 = some ⟨2, 9, 14, 13⟩ := by
  rfl

private theorem edge3_031 :
    hop3 ⟨11, 7, 16, 15⟩ 1 = some ⟨2, 9, 14, 13⟩ := by
  rfl

private theorem edge3_032 :
    hop3 ⟨11, 7, 16, 16⟩ 0 = some ⟨2, 9, 14, 14⟩ := by
  rfl

private theorem edge3_033 :
    hop3 ⟨11, 7, 16, 16⟩ 1 = some ⟨2, 9, 14, 14⟩ := by
  rfl

private theorem edge3_034 :
    hop3 ⟨11, 7, 16, 17⟩ 0 = some ⟨2, 9, 14, 15⟩ := by
  rfl

private theorem edge3_035 :
    hop3 ⟨11, 7, 16, 17⟩ 1 = some ⟨2, 9, 14, 15⟩ := by
  rfl

private theorem edge3_036 :
    hop3 ⟨11, 7, 16, 18⟩ 0 = some ⟨2, 9, 14, 16⟩ := by
  rfl

private theorem edge3_037 :
    hop3 ⟨11, 7, 16, 18⟩ 1 = some ⟨2, 9, 14, 16⟩ := by
  rfl

private theorem edge4_000 :
    hop4 ⟨2, 9, 14, 7⟩ 0 = none := by
  rfl

private theorem edge4_001 :
    hop4 ⟨2, 9, 14, 7⟩ 1 = none := by
  rfl

private theorem edge4_002 :
    hop4 ⟨2, 9, 14, 8⟩ 0 = none := by
  rfl

private theorem edge4_003 :
    hop4 ⟨2, 9, 14, 8⟩ 1 = none := by
  rfl

private theorem edge4_004 :
    hop4 ⟨2, 9, 14, 9⟩ 0 = none := by
  rfl

private theorem edge4_005 :
    hop4 ⟨2, 9, 14, 9⟩ 1 = some ⟨5, 9, 9, 0⟩ := by
  rfl

private theorem edge4_006 :
    hop4 ⟨2, 9, 14, 10⟩ 0 = some ⟨5, 9, 9, 1⟩ := by
  rfl

private theorem edge4_007 :
    hop4 ⟨2, 9, 14, 10⟩ 1 = some ⟨5, 9, 9, 2⟩ := by
  rfl

private theorem edge4_008 :
    hop4 ⟨2, 9, 14, 11⟩ 0 = some ⟨5, 9, 9, 3⟩ := by
  rfl

private theorem edge4_009 :
    hop4 ⟨2, 9, 14, 11⟩ 1 = some ⟨5, 9, 9, 4⟩ := by
  rfl

private theorem edge4_010 :
    hop4 ⟨2, 9, 14, 12⟩ 0 = some ⟨5, 9, 9, 5⟩ := by
  rfl

private theorem edge4_011 :
    hop4 ⟨2, 9, 14, 12⟩ 1 = some ⟨5, 9, 9, 6⟩ := by
  rfl

private theorem edge4_012 :
    hop4 ⟨2, 9, 14, 13⟩ 0 = some ⟨5, 9, 9, 7⟩ := by
  rfl

private theorem edge4_013 :
    hop4 ⟨2, 9, 14, 13⟩ 1 = some ⟨5, 9, 9, 8⟩ := by
  rfl

private theorem edge4_014 :
    hop4 ⟨2, 9, 14, 14⟩ 0 = some ⟨5, 9, 9, 9⟩ := by
  rfl

private theorem edge4_015 :
    hop4 ⟨2, 9, 14, 14⟩ 1 = some ⟨5, 9, 9, 10⟩ := by
  rfl

private theorem edge4_016 :
    hop4 ⟨2, 9, 14, 15⟩ 0 = some ⟨5, 9, 9, 11⟩ := by
  rfl

private theorem edge4_017 :
    hop4 ⟨2, 9, 14, 15⟩ 1 = some ⟨5, 9, 9, 12⟩ := by
  rfl

private theorem edge4_018 :
    hop4 ⟨2, 9, 14, 6⟩ 0 = none := by
  rfl

private theorem edge4_019 :
    hop4 ⟨2, 9, 14, 6⟩ 1 = none := by
  rfl

private theorem edge4_020 :
    hop4 ⟨2, 9, 14, 16⟩ 0 = some ⟨5, 9, 9, 13⟩ := by
  rfl

private theorem edge4_021 :
    hop4 ⟨2, 9, 14, 16⟩ 1 = some ⟨5, 9, 9, 14⟩ := by
  rfl

private theorem edge5_000 :
    hop5 ⟨5, 9, 9, 0⟩ 0 = none := by
  rfl

private theorem edge5_001 :
    hop5 ⟨5, 9, 9, 0⟩ 1 = none := by
  rfl

private theorem edge5_002 :
    hop5 ⟨5, 9, 9, 1⟩ 0 = none := by
  rfl

private theorem edge5_003 :
    hop5 ⟨5, 9, 9, 1⟩ 1 = none := by
  rfl

private theorem edge5_004 :
    hop5 ⟨5, 9, 9, 2⟩ 0 = none := by
  rfl

private theorem edge5_005 :
    hop5 ⟨5, 9, 9, 2⟩ 1 = none := by
  rfl

private theorem edge5_006 :
    hop5 ⟨5, 9, 9, 3⟩ 0 = none := by
  rfl

private theorem edge5_007 :
    hop5 ⟨5, 9, 9, 3⟩ 1 = none := by
  rfl

private theorem edge5_008 :
    hop5 ⟨5, 9, 9, 4⟩ 0 = none := by
  rfl

private theorem edge5_009 :
    hop5 ⟨5, 9, 9, 4⟩ 1 = none := by
  rfl

private theorem edge5_010 :
    hop5 ⟨5, 9, 9, 5⟩ 0 = none := by
  rfl

private theorem edge5_011 :
    hop5 ⟨5, 9, 9, 5⟩ 1 = none := by
  rfl

private theorem edge5_012 :
    hop5 ⟨5, 9, 9, 6⟩ 0 = none := by
  rfl

private theorem edge5_013 :
    hop5 ⟨5, 9, 9, 6⟩ 1 = none := by
  rfl

private theorem edge5_014 :
    hop5 ⟨5, 9, 9, 7⟩ 0 = none := by
  rfl

private theorem edge5_015 :
    hop5 ⟨5, 9, 9, 7⟩ 1 = none := by
  rfl

private theorem edge5_016 :
    hop5 ⟨5, 9, 9, 8⟩ 0 = none := by
  rfl

private theorem edge5_017 :
    hop5 ⟨5, 9, 9, 8⟩ 1 = none := by
  rfl

private theorem edge5_018 :
    hop5 ⟨5, 9, 9, 9⟩ 0 = none := by
  rfl

private theorem edge5_019 :
    hop5 ⟨5, 9, 9, 9⟩ 1 = some ⟨11, 9, 9, 9⟩ := by
  rfl

private theorem edge5_020 :
    hop5 ⟨5, 9, 9, 10⟩ 0 = some ⟨11, 9, 9, 0⟩ := by
  rfl

private theorem edge5_021 :
    hop5 ⟨5, 9, 9, 10⟩ 1 = some ⟨11, 9, 9, 1⟩ := by
  rfl

private theorem edge5_022 :
    hop5 ⟨5, 9, 9, 11⟩ 0 = some ⟨11, 9, 9, 2⟩ := by
  rfl

private theorem edge5_023 :
    hop5 ⟨5, 9, 9, 11⟩ 1 = some ⟨11, 9, 9, 3⟩ := by
  rfl

private theorem edge5_024 :
    hop5 ⟨5, 9, 9, 12⟩ 0 = some ⟨11, 9, 9, 4⟩ := by
  rfl

private theorem edge5_025 :
    hop5 ⟨5, 9, 9, 12⟩ 1 = some ⟨11, 9, 9, 5⟩ := by
  rfl

private theorem edge5_026 :
    hop5 ⟨5, 9, 9, 13⟩ 0 = some ⟨11, 9, 9, 6⟩ := by
  rfl

private theorem edge5_027 :
    hop5 ⟨5, 9, 9, 13⟩ 1 = some ⟨11, 9, 9, 7⟩ := by
  rfl

private theorem edge5_028 :
    hop5 ⟨5, 9, 9, 14⟩ 0 = some ⟨11, 9, 9, 8⟩ := by
  rfl

private theorem edge5_029 :
    hop5 ⟨5, 9, 9, 14⟩ 1 = some ⟨11, 9, 9, 9⟩ := by
  rfl

private theorem edge6_000 :
    hop6 ⟨11, 9, 9, 9⟩ 0 = some ⟨2, 1, 9, 9⟩ := by
  rfl

private theorem edge6_001 :
    hop6 ⟨11, 9, 9, 9⟩ 1 = some ⟨2, 2, 0, 0⟩ := by
  rfl

private theorem edge6_002 :
    hop6 ⟨11, 9, 9, 0⟩ 0 = some ⟨2, 1, 9, 10⟩ := by
  rfl

private theorem edge6_003 :
    hop6 ⟨11, 9, 9, 0⟩ 1 = some ⟨2, 1, 9, 10⟩ := by
  rfl

private theorem edge6_004 :
    hop6 ⟨11, 9, 9, 1⟩ 0 = some ⟨2, 1, 9, 11⟩ := by
  rfl

private theorem edge6_005 :
    hop6 ⟨11, 9, 9, 1⟩ 1 = some ⟨2, 1, 9, 11⟩ := by
  rfl

private theorem edge6_006 :
    hop6 ⟨11, 9, 9, 2⟩ 0 = some ⟨2, 1, 9, 12⟩ := by
  rfl

private theorem edge6_007 :
    hop6 ⟨11, 9, 9, 2⟩ 1 = some ⟨2, 1, 9, 12⟩ := by
  rfl

private theorem edge6_008 :
    hop6 ⟨11, 9, 9, 3⟩ 0 = some ⟨2, 1, 9, 13⟩ := by
  rfl

private theorem edge6_009 :
    hop6 ⟨11, 9, 9, 3⟩ 1 = some ⟨2, 1, 9, 13⟩ := by
  rfl

private theorem edge6_010 :
    hop6 ⟨11, 9, 9, 4⟩ 0 = some ⟨2, 1, 9, 14⟩ := by
  rfl

private theorem edge6_011 :
    hop6 ⟨11, 9, 9, 4⟩ 1 = some ⟨2, 1, 9, 14⟩ := by
  rfl

private theorem edge6_012 :
    hop6 ⟨11, 9, 9, 5⟩ 0 = some ⟨2, 1, 9, 15⟩ := by
  rfl

private theorem edge6_013 :
    hop6 ⟨11, 9, 9, 5⟩ 1 = some ⟨2, 1, 9, 15⟩ := by
  rfl

private theorem edge6_014 :
    hop6 ⟨11, 9, 9, 6⟩ 0 = some ⟨2, 1, 9, 16⟩ := by
  rfl

private theorem edge6_015 :
    hop6 ⟨11, 9, 9, 6⟩ 1 = some ⟨2, 1, 9, 16⟩ := by
  rfl

private theorem edge6_016 :
    hop6 ⟨11, 9, 9, 7⟩ 0 = some ⟨2, 1, 9, 17⟩ := by
  rfl

private theorem edge6_017 :
    hop6 ⟨11, 9, 9, 7⟩ 1 = some ⟨2, 1, 9, 17⟩ := by
  rfl

private theorem edge6_018 :
    hop6 ⟨11, 9, 9, 8⟩ 0 = some ⟨2, 1, 9, 18⟩ := by
  rfl

private theorem edge6_019 :
    hop6 ⟨11, 9, 9, 8⟩ 1 = some ⟨2, 1, 9, 18⟩ := by
  rfl

private theorem edge7_000 :
    hop7 ⟨2, 1, 9, 9⟩ 0 = some ⟨4, 2, 18, 18⟩ := by
  rfl

private theorem edge7_001 :
    hop7 ⟨2, 1, 9, 9⟩ 1 = some ⟨4, 3, 9, 9⟩ := by
  rfl

private theorem edge7_002 :
    hop7 ⟨2, 2, 0, 0⟩ 0 = some ⟨4, 4, 0, 0⟩ := by
  rfl

private theorem edge7_003 :
    hop7 ⟨2, 2, 0, 0⟩ 1 = some ⟨4, 4, 0, 1⟩ := by
  rfl

private theorem edge7_004 :
    hop7 ⟨2, 1, 9, 10⟩ 0 = some ⟨4, 3, 9, 0⟩ := by
  rfl

private theorem edge7_005 :
    hop7 ⟨2, 1, 9, 10⟩ 1 = some ⟨4, 3, 9, 1⟩ := by
  rfl

private theorem edge7_006 :
    hop7 ⟨2, 1, 9, 11⟩ 0 = some ⟨4, 3, 9, 2⟩ := by
  rfl

private theorem edge7_007 :
    hop7 ⟨2, 1, 9, 11⟩ 1 = some ⟨4, 3, 9, 3⟩ := by
  rfl

private theorem edge7_008 :
    hop7 ⟨2, 1, 9, 12⟩ 0 = some ⟨4, 3, 9, 4⟩ := by
  rfl

private theorem edge7_009 :
    hop7 ⟨2, 1, 9, 12⟩ 1 = some ⟨4, 3, 9, 5⟩ := by
  rfl

private theorem edge7_010 :
    hop7 ⟨2, 1, 9, 13⟩ 0 = some ⟨4, 3, 9, 6⟩ := by
  rfl

private theorem edge7_011 :
    hop7 ⟨2, 1, 9, 13⟩ 1 = some ⟨4, 3, 9, 7⟩ := by
  rfl

private theorem edge7_012 :
    hop7 ⟨2, 1, 9, 14⟩ 0 = some ⟨4, 3, 9, 8⟩ := by
  rfl

private theorem edge7_013 :
    hop7 ⟨2, 1, 9, 14⟩ 1 = some ⟨4, 3, 9, 9⟩ := by
  rfl

private theorem edge7_014 :
    hop7 ⟨2, 1, 9, 15⟩ 0 = some ⟨4, 3, 9, 10⟩ := by
  rfl

private theorem edge7_015 :
    hop7 ⟨2, 1, 9, 15⟩ 1 = some ⟨4, 3, 9, 11⟩ := by
  rfl

private theorem edge7_016 :
    hop7 ⟨2, 1, 9, 16⟩ 0 = some ⟨4, 3, 9, 12⟩ := by
  rfl

private theorem edge7_017 :
    hop7 ⟨2, 1, 9, 16⟩ 1 = some ⟨4, 3, 9, 13⟩ := by
  rfl

private theorem edge7_018 :
    hop7 ⟨2, 1, 9, 17⟩ 0 = some ⟨4, 3, 9, 14⟩ := by
  rfl

private theorem edge7_019 :
    hop7 ⟨2, 1, 9, 17⟩ 1 = some ⟨4, 3, 9, 15⟩ := by
  rfl

private theorem edge7_020 :
    hop7 ⟨2, 1, 9, 18⟩ 0 = some ⟨4, 3, 9, 16⟩ := by
  rfl

private theorem edge7_021 :
    hop7 ⟨2, 1, 9, 18⟩ 1 = some ⟨4, 3, 9, 17⟩ := by
  rfl

private theorem edge8_000 :
    hop8 ⟨4, 2, 18, 18⟩ 0 = some ⟨8, 5, 17, 17⟩ := by
  rfl

private theorem edge8_001 :
    hop8 ⟨4, 2, 18, 18⟩ 1 = some ⟨8, 5, 17, 18⟩ := by
  rfl

private theorem edge8_002 :
    hop8 ⟨4, 3, 9, 9⟩ 0 = some ⟨8, 6, 18, 18⟩ := by
  rfl

private theorem edge8_003 :
    hop8 ⟨4, 3, 9, 9⟩ 1 = some ⟨8, 7, 9, 9⟩ := by
  rfl

private theorem edge8_004 :
    hop8 ⟨4, 4, 0, 0⟩ 0 = some ⟨8, 8, 0, 0⟩ := by
  rfl

private theorem edge8_005 :
    hop8 ⟨4, 4, 0, 0⟩ 1 = some ⟨8, 8, 0, 1⟩ := by
  rfl

private theorem edge8_006 :
    hop8 ⟨4, 4, 0, 1⟩ 0 = some ⟨8, 8, 0, 2⟩ := by
  rfl

private theorem edge8_007 :
    hop8 ⟨4, 4, 0, 1⟩ 1 = some ⟨8, 8, 0, 3⟩ := by
  rfl

private theorem edge8_008 :
    hop8 ⟨4, 3, 9, 0⟩ 0 = some ⟨8, 6, 18, 0⟩ := by
  rfl

private theorem edge8_009 :
    hop8 ⟨4, 3, 9, 0⟩ 1 = some ⟨8, 6, 18, 1⟩ := by
  rfl

private theorem edge8_010 :
    hop8 ⟨4, 3, 9, 1⟩ 0 = some ⟨8, 6, 18, 2⟩ := by
  rfl

private theorem edge8_011 :
    hop8 ⟨4, 3, 9, 1⟩ 1 = some ⟨8, 6, 18, 3⟩ := by
  rfl

private theorem edge8_012 :
    hop8 ⟨4, 3, 9, 2⟩ 0 = some ⟨8, 6, 18, 4⟩ := by
  rfl

private theorem edge8_013 :
    hop8 ⟨4, 3, 9, 2⟩ 1 = some ⟨8, 6, 18, 5⟩ := by
  rfl

private theorem edge8_014 :
    hop8 ⟨4, 3, 9, 3⟩ 0 = some ⟨8, 6, 18, 6⟩ := by
  rfl

private theorem edge8_015 :
    hop8 ⟨4, 3, 9, 3⟩ 1 = some ⟨8, 6, 18, 7⟩ := by
  rfl

private theorem edge8_016 :
    hop8 ⟨4, 3, 9, 4⟩ 0 = some ⟨8, 6, 18, 8⟩ := by
  rfl

private theorem edge8_017 :
    hop8 ⟨4, 3, 9, 4⟩ 1 = some ⟨8, 6, 18, 9⟩ := by
  rfl

private theorem edge8_018 :
    hop8 ⟨4, 3, 9, 5⟩ 0 = some ⟨8, 6, 18, 10⟩ := by
  rfl

private theorem edge8_019 :
    hop8 ⟨4, 3, 9, 5⟩ 1 = some ⟨8, 6, 18, 11⟩ := by
  rfl

private theorem edge8_020 :
    hop8 ⟨4, 3, 9, 6⟩ 0 = some ⟨8, 6, 18, 12⟩ := by
  rfl

private theorem edge8_021 :
    hop8 ⟨4, 3, 9, 6⟩ 1 = some ⟨8, 6, 18, 13⟩ := by
  rfl

private theorem edge8_022 :
    hop8 ⟨4, 3, 9, 7⟩ 0 = some ⟨8, 6, 18, 14⟩ := by
  rfl

private theorem edge8_023 :
    hop8 ⟨4, 3, 9, 7⟩ 1 = some ⟨8, 6, 18, 15⟩ := by
  rfl

private theorem edge8_024 :
    hop8 ⟨4, 3, 9, 8⟩ 0 = some ⟨8, 6, 18, 16⟩ := by
  rfl

private theorem edge8_025 :
    hop8 ⟨4, 3, 9, 8⟩ 1 = some ⟨8, 6, 18, 17⟩ := by
  rfl

private theorem edge8_026 :
    hop8 ⟨4, 3, 9, 10⟩ 0 = some ⟨8, 7, 9, 0⟩ := by
  rfl

private theorem edge8_027 :
    hop8 ⟨4, 3, 9, 10⟩ 1 = some ⟨8, 7, 9, 1⟩ := by
  rfl

private theorem edge8_028 :
    hop8 ⟨4, 3, 9, 11⟩ 0 = some ⟨8, 7, 9, 2⟩ := by
  rfl

private theorem edge8_029 :
    hop8 ⟨4, 3, 9, 11⟩ 1 = some ⟨8, 7, 9, 3⟩ := by
  rfl

private theorem edge8_030 :
    hop8 ⟨4, 3, 9, 12⟩ 0 = some ⟨8, 7, 9, 4⟩ := by
  rfl

private theorem edge8_031 :
    hop8 ⟨4, 3, 9, 12⟩ 1 = some ⟨8, 7, 9, 5⟩ := by
  rfl

private theorem edge8_032 :
    hop8 ⟨4, 3, 9, 13⟩ 0 = some ⟨8, 7, 9, 6⟩ := by
  rfl

private theorem edge8_033 :
    hop8 ⟨4, 3, 9, 13⟩ 1 = some ⟨8, 7, 9, 7⟩ := by
  rfl

private theorem edge8_034 :
    hop8 ⟨4, 3, 9, 14⟩ 0 = some ⟨8, 7, 9, 8⟩ := by
  rfl

private theorem edge8_035 :
    hop8 ⟨4, 3, 9, 14⟩ 1 = some ⟨8, 7, 9, 9⟩ := by
  rfl

private theorem edge8_036 :
    hop8 ⟨4, 3, 9, 15⟩ 0 = some ⟨8, 7, 9, 10⟩ := by
  rfl

private theorem edge8_037 :
    hop8 ⟨4, 3, 9, 15⟩ 1 = some ⟨8, 7, 9, 11⟩ := by
  rfl

private theorem edge8_038 :
    hop8 ⟨4, 3, 9, 16⟩ 0 = some ⟨8, 7, 9, 12⟩ := by
  rfl

private theorem edge8_039 :
    hop8 ⟨4, 3, 9, 16⟩ 1 = some ⟨8, 7, 9, 13⟩ := by
  rfl

private theorem edge8_040 :
    hop8 ⟨4, 3, 9, 17⟩ 0 = some ⟨8, 7, 9, 14⟩ := by
  rfl

private theorem edge8_041 :
    hop8 ⟨4, 3, 9, 17⟩ 1 = some ⟨8, 7, 9, 15⟩ := by
  rfl

private theorem head_step0
    (x : Nat) (q r : Quad) (b : Nat)
    (hrow : Head0 x q) (hb : b = 0 ∨ b = 1)
    (he : hop0 q b = some r) : Head1 x r := by
  cases hrow with
  | n000 =>
    rcases hb with rfl | rfl
    · rw [edge0_000] at he
      have hr : ⟨14, 8, 18, 0⟩ = r := Option.some.inj he
      subst r
      exact Head1.n000
    · rw [edge0_001] at he
      have hr : ⟨14, 8, 18, 1⟩ = r := Option.some.inj he
      subst r
      exact Head1.n001
  | n001 =>
    rcases hb with rfl | rfl
    · rw [edge0_002] at he
      have hr : ⟨14, 8, 18, 2⟩ = r := Option.some.inj he
      subst r
      exact Head1.n002
    · rw [edge0_003] at he
      have hr : ⟨14, 8, 18, 3⟩ = r := Option.some.inj he
      subst r
      exact Head1.n003
  | n002 =>
    rcases hb with rfl | rfl
    · rw [edge0_004] at he
      have hr : ⟨14, 8, 18, 4⟩ = r := Option.some.inj he
      subst r
      exact Head1.n004
    · rw [edge0_005] at he
      have hr : ⟨14, 8, 18, 5⟩ = r := Option.some.inj he
      subst r
      exact Head1.n005
  | n003 =>
    rcases hb with rfl | rfl
    · rw [edge0_006] at he
      have hr : ⟨14, 8, 18, 6⟩ = r := Option.some.inj he
      subst r
      exact Head1.n006
    · rw [edge0_007] at he
      have hr : ⟨14, 8, 18, 7⟩ = r := Option.some.inj he
      subst r
      exact Head1.n007
  | n004 =>
    rcases hb with rfl | rfl
    · rw [edge0_008] at he
      have hr : ⟨14, 8, 18, 8⟩ = r := Option.some.inj he
      subst r
      exact Head1.n008
    · rw [edge0_009] at he
      have hr : ⟨14, 8, 18, 9⟩ = r := Option.some.inj he
      subst r
      exact Head1.n009
  | n005 =>
    rcases hb with rfl | rfl
    · rw [edge0_010] at he
      have hr : ⟨14, 8, 18, 10⟩ = r := Option.some.inj he
      subst r
      exact Head1.n010
    · rw [edge0_011] at he
      have hr : ⟨14, 8, 18, 11⟩ = r := Option.some.inj he
      subst r
      exact Head1.n011
  | n006 =>
    rcases hb with rfl | rfl
    · rw [edge0_012] at he
      have hr : ⟨14, 8, 18, 12⟩ = r := Option.some.inj he
      subst r
      exact Head1.n012
    · rw [edge0_013] at he
      have hr : ⟨14, 8, 18, 13⟩ = r := Option.some.inj he
      subst r
      exact Head1.n013
  | n007 =>
    rcases hb with rfl | rfl
    · rw [edge0_014] at he
      have hr : ⟨14, 8, 18, 14⟩ = r := Option.some.inj he
      subst r
      exact Head1.n014
    · rw [edge0_015] at he
      have hr : ⟨14, 8, 18, 15⟩ = r := Option.some.inj he
      subst r
      exact Head1.n015
  | n008 =>
    rcases hb with rfl | rfl
    · rw [edge0_016] at he
      have hr : ⟨14, 8, 18, 16⟩ = r := Option.some.inj he
      subst r
      exact Head1.n016
    · rw [edge0_017] at he
      have hr : ⟨14, 8, 18, 17⟩ = r := Option.some.inj he
      subst r
      exact Head1.n017
  | n009 =>
    rcases hb with rfl | rfl
    · rw [edge0_018] at he
      have hr : ⟨14, 8, 18, 18⟩ = r := Option.some.inj he
      subst r
      exact Head1.n018
    · rw [edge0_019] at he
      cases he
  | n010 =>
    rcases hb with rfl | rfl
    · rw [edge0_020] at he
      cases he
    · rw [edge0_021] at he
      cases he
  | n011 =>
    rcases hb with rfl | rfl
    · rw [edge0_022] at he
      cases he
    · rw [edge0_023] at he
      cases he
  | n012 =>
    rcases hb with rfl | rfl
    · rw [edge0_024] at he
      cases he
    · rw [edge0_025] at he
      cases he
  | n013 =>
    rcases hb with rfl | rfl
    · rw [edge0_026] at he
      cases he
    · rw [edge0_027] at he
      cases he
  | n014 =>
    rcases hb with rfl | rfl
    · rw [edge0_028] at he
      cases he
    · rw [edge0_029] at he
      cases he
  | n015 =>
    rcases hb with rfl | rfl
    · rw [edge0_030] at he
      cases he
    · rw [edge0_031] at he
      cases he
  | n016 =>
    rcases hb with rfl | rfl
    · rw [edge0_032] at he
      cases he
    · rw [edge0_033] at he
      cases he
  | n017 =>
    rcases hb with rfl | rfl
    · rw [edge0_034] at he
      cases he
    · rw [edge0_035] at he
      cases he
  | n018 =>
    rcases hb with rfl | rfl
    · rw [edge0_036] at he
      cases he
    · rw [edge0_037] at he
      cases he

private theorem head_step1
    (x : Nat) (q r : Quad) (b : Nat)
    (hrow : Head1 x q) (hb : b = 0 ∨ b = 1)
    (he : hop1 q b = some r) : Head2 x r := by
  cases hrow with
  | n000 =>
    rcases hb with rfl | rfl
    · rw [edge1_000] at he
      have hr : ⟨5, 13, 17, 9⟩ = r := Option.some.inj he
      subst r
      exact Head2.n000
    · rw [edge1_001] at he
      have hr : ⟨5, 13, 17, 9⟩ = r := Option.some.inj he
      subst r
      exact Head2.n000
  | n001 =>
    rcases hb with rfl | rfl
    · rw [edge1_002] at he
      have hr : ⟨5, 13, 17, 10⟩ = r := Option.some.inj he
      subst r
      exact Head2.n001
    · rw [edge1_003] at he
      have hr : ⟨5, 13, 17, 10⟩ = r := Option.some.inj he
      subst r
      exact Head2.n001
  | n002 =>
    rcases hb with rfl | rfl
    · rw [edge1_004] at he
      have hr : ⟨5, 13, 17, 11⟩ = r := Option.some.inj he
      subst r
      exact Head2.n002
    · rw [edge1_005] at he
      have hr : ⟨5, 13, 17, 11⟩ = r := Option.some.inj he
      subst r
      exact Head2.n002
  | n003 =>
    rcases hb with rfl | rfl
    · rw [edge1_006] at he
      have hr : ⟨5, 13, 17, 12⟩ = r := Option.some.inj he
      subst r
      exact Head2.n003
    · rw [edge1_007] at he
      have hr : ⟨5, 13, 17, 12⟩ = r := Option.some.inj he
      subst r
      exact Head2.n003
  | n004 =>
    rcases hb with rfl | rfl
    · rw [edge1_008] at he
      have hr : ⟨5, 13, 17, 13⟩ = r := Option.some.inj he
      subst r
      exact Head2.n004
    · rw [edge1_009] at he
      have hr : ⟨5, 13, 17, 13⟩ = r := Option.some.inj he
      subst r
      exact Head2.n004
  | n005 =>
    rcases hb with rfl | rfl
    · rw [edge1_010] at he
      have hr : ⟨5, 13, 17, 14⟩ = r := Option.some.inj he
      subst r
      exact Head2.n005
    · rw [edge1_011] at he
      have hr : ⟨5, 13, 17, 14⟩ = r := Option.some.inj he
      subst r
      exact Head2.n005
  | n006 =>
    rcases hb with rfl | rfl
    · rw [edge1_012] at he
      have hr : ⟨5, 13, 17, 15⟩ = r := Option.some.inj he
      subst r
      exact Head2.n006
    · rw [edge1_013] at he
      have hr : ⟨5, 13, 17, 15⟩ = r := Option.some.inj he
      subst r
      exact Head2.n006
  | n007 =>
    rcases hb with rfl | rfl
    · rw [edge1_014] at he
      have hr : ⟨5, 13, 17, 16⟩ = r := Option.some.inj he
      subst r
      exact Head2.n007
    · rw [edge1_015] at he
      have hr : ⟨5, 13, 17, 16⟩ = r := Option.some.inj he
      subst r
      exact Head2.n007
  | n008 =>
    rcases hb with rfl | rfl
    · rw [edge1_016] at he
      have hr : ⟨5, 13, 17, 17⟩ = r := Option.some.inj he
      subst r
      exact Head2.n008
    · rw [edge1_017] at he
      have hr : ⟨5, 13, 17, 17⟩ = r := Option.some.inj he
      subst r
      exact Head2.n008
  | n009 =>
    rcases hb with rfl | rfl
    · rw [edge1_018] at he
      have hr : ⟨5, 13, 17, 8⟩ = r := Option.some.inj he
      subst r
      exact Head2.n009
    · rw [edge1_019] at he
      have hr : ⟨5, 13, 17, 9⟩ = r := Option.some.inj he
      subst r
      exact Head2.n010
  | n010 =>
    rcases hb with rfl | rfl
    · rw [edge1_020] at he
      have hr : ⟨5, 13, 17, 10⟩ = r := Option.some.inj he
      subst r
      exact Head2.n011
    · rw [edge1_021] at he
      have hr : ⟨5, 13, 17, 10⟩ = r := Option.some.inj he
      subst r
      exact Head2.n011
  | n011 =>
    rcases hb with rfl | rfl
    · rw [edge1_022] at he
      have hr : ⟨5, 13, 17, 11⟩ = r := Option.some.inj he
      subst r
      exact Head2.n012
    · rw [edge1_023] at he
      have hr : ⟨5, 13, 17, 11⟩ = r := Option.some.inj he
      subst r
      exact Head2.n012
  | n012 =>
    rcases hb with rfl | rfl
    · rw [edge1_024] at he
      have hr : ⟨5, 13, 17, 12⟩ = r := Option.some.inj he
      subst r
      exact Head2.n013
    · rw [edge1_025] at he
      have hr : ⟨5, 13, 17, 12⟩ = r := Option.some.inj he
      subst r
      exact Head2.n013
  | n013 =>
    rcases hb with rfl | rfl
    · rw [edge1_026] at he
      have hr : ⟨5, 13, 17, 13⟩ = r := Option.some.inj he
      subst r
      exact Head2.n014
    · rw [edge1_027] at he
      have hr : ⟨5, 13, 17, 13⟩ = r := Option.some.inj he
      subst r
      exact Head2.n014
  | n014 =>
    rcases hb with rfl | rfl
    · rw [edge1_028] at he
      have hr : ⟨5, 13, 17, 14⟩ = r := Option.some.inj he
      subst r
      exact Head2.n015
    · rw [edge1_029] at he
      have hr : ⟨5, 13, 17, 14⟩ = r := Option.some.inj he
      subst r
      exact Head2.n015
  | n015 =>
    rcases hb with rfl | rfl
    · rw [edge1_030] at he
      have hr : ⟨5, 13, 17, 15⟩ = r := Option.some.inj he
      subst r
      exact Head2.n016
    · rw [edge1_031] at he
      have hr : ⟨5, 13, 17, 15⟩ = r := Option.some.inj he
      subst r
      exact Head2.n016
  | n016 =>
    rcases hb with rfl | rfl
    · rw [edge1_032] at he
      have hr : ⟨5, 13, 17, 16⟩ = r := Option.some.inj he
      subst r
      exact Head2.n017
    · rw [edge1_033] at he
      have hr : ⟨5, 13, 17, 16⟩ = r := Option.some.inj he
      subst r
      exact Head2.n017
  | n017 =>
    rcases hb with rfl | rfl
    · rw [edge1_034] at he
      have hr : ⟨5, 13, 17, 17⟩ = r := Option.some.inj he
      subst r
      exact Head2.n018
    · rw [edge1_035] at he
      have hr : ⟨5, 13, 17, 17⟩ = r := Option.some.inj he
      subst r
      exact Head2.n018
  | n018 =>
    rcases hb with rfl | rfl
    · rw [edge1_036] at he
      have hr : ⟨5, 13, 17, 18⟩ = r := Option.some.inj he
      subst r
      exact Head2.n019
    · rw [edge1_037] at he
      have hr : ⟨5, 13, 17, 18⟩ = r := Option.some.inj he
      subst r
      exact Head2.n019

private theorem head_step2
    (x : Nat) (q r : Quad) (b : Nat)
    (hrow : Head2 x q) (hb : b = 0 ∨ b = 1)
    (he : hop2 q b = some r) : Head3 x r := by
  cases hrow with
  | n000 =>
    rcases hb with rfl | rfl
    · rw [edge2_000] at he
      cases he
    · rw [edge2_001] at he
      have hr : ⟨11, 7, 16, 0⟩ = r := Option.some.inj he
      subst r
      exact Head3.n000
  | n001 =>
    rcases hb with rfl | rfl
    · rw [edge2_002] at he
      have hr : ⟨11, 7, 16, 1⟩ = r := Option.some.inj he
      subst r
      exact Head3.n001
    · rw [edge2_003] at he
      have hr : ⟨11, 7, 16, 2⟩ = r := Option.some.inj he
      subst r
      exact Head3.n002
  | n002 =>
    rcases hb with rfl | rfl
    · rw [edge2_004] at he
      have hr : ⟨11, 7, 16, 3⟩ = r := Option.some.inj he
      subst r
      exact Head3.n003
    · rw [edge2_005] at he
      have hr : ⟨11, 7, 16, 4⟩ = r := Option.some.inj he
      subst r
      exact Head3.n004
  | n003 =>
    rcases hb with rfl | rfl
    · rw [edge2_006] at he
      have hr : ⟨11, 7, 16, 5⟩ = r := Option.some.inj he
      subst r
      exact Head3.n005
    · rw [edge2_007] at he
      have hr : ⟨11, 7, 16, 6⟩ = r := Option.some.inj he
      subst r
      exact Head3.n006
  | n004 =>
    rcases hb with rfl | rfl
    · rw [edge2_008] at he
      have hr : ⟨11, 7, 16, 7⟩ = r := Option.some.inj he
      subst r
      exact Head3.n007
    · rw [edge2_009] at he
      have hr : ⟨11, 7, 16, 8⟩ = r := Option.some.inj he
      subst r
      exact Head3.n008
  | n005 =>
    rcases hb with rfl | rfl
    · rw [edge2_010] at he
      have hr : ⟨11, 7, 16, 9⟩ = r := Option.some.inj he
      subst r
      exact Head3.n009
    · rw [edge2_011] at he
      have hr : ⟨11, 7, 16, 10⟩ = r := Option.some.inj he
      subst r
      exact Head3.n010
  | n006 =>
    rcases hb with rfl | rfl
    · rw [edge2_012] at he
      have hr : ⟨11, 7, 16, 11⟩ = r := Option.some.inj he
      subst r
      exact Head3.n011
    · rw [edge2_013] at he
      have hr : ⟨11, 7, 16, 12⟩ = r := Option.some.inj he
      subst r
      exact Head3.n012
  | n007 =>
    rcases hb with rfl | rfl
    · rw [edge2_014] at he
      have hr : ⟨11, 7, 16, 13⟩ = r := Option.some.inj he
      subst r
      exact Head3.n013
    · rw [edge2_015] at he
      have hr : ⟨11, 7, 16, 14⟩ = r := Option.some.inj he
      subst r
      exact Head3.n014
  | n008 =>
    rcases hb with rfl | rfl
    · rw [edge2_016] at he
      have hr : ⟨11, 7, 16, 15⟩ = r := Option.some.inj he
      subst r
      exact Head3.n015
    · rw [edge2_017] at he
      have hr : ⟨11, 7, 16, 16⟩ = r := Option.some.inj he
      subst r
      exact Head3.n016
  | n009 =>
    rcases hb with rfl | rfl
    · rw [edge2_018] at he
      cases he
    · rw [edge2_019] at he
      cases he
  | n010 =>
    rcases hb with rfl | rfl
    · rw [edge2_000] at he
      cases he
    · rw [edge2_001] at he
      have hr : ⟨11, 7, 16, 0⟩ = r := Option.some.inj he
      subst r
      exact Head3.n017
  | n011 =>
    rcases hb with rfl | rfl
    · rw [edge2_002] at he
      have hr : ⟨11, 7, 16, 1⟩ = r := Option.some.inj he
      subst r
      exact Head3.n018
    · rw [edge2_003] at he
      have hr : ⟨11, 7, 16, 2⟩ = r := Option.some.inj he
      subst r
      exact Head3.n019
  | n012 =>
    rcases hb with rfl | rfl
    · rw [edge2_004] at he
      have hr : ⟨11, 7, 16, 3⟩ = r := Option.some.inj he
      subst r
      exact Head3.n020
    · rw [edge2_005] at he
      have hr : ⟨11, 7, 16, 4⟩ = r := Option.some.inj he
      subst r
      exact Head3.n021
  | n013 =>
    rcases hb with rfl | rfl
    · rw [edge2_006] at he
      have hr : ⟨11, 7, 16, 5⟩ = r := Option.some.inj he
      subst r
      exact Head3.n022
    · rw [edge2_007] at he
      have hr : ⟨11, 7, 16, 6⟩ = r := Option.some.inj he
      subst r
      exact Head3.n023
  | n014 =>
    rcases hb with rfl | rfl
    · rw [edge2_008] at he
      have hr : ⟨11, 7, 16, 7⟩ = r := Option.some.inj he
      subst r
      exact Head3.n024
    · rw [edge2_009] at he
      have hr : ⟨11, 7, 16, 8⟩ = r := Option.some.inj he
      subst r
      exact Head3.n025
  | n015 =>
    rcases hb with rfl | rfl
    · rw [edge2_010] at he
      have hr : ⟨11, 7, 16, 9⟩ = r := Option.some.inj he
      subst r
      exact Head3.n026
    · rw [edge2_011] at he
      have hr : ⟨11, 7, 16, 10⟩ = r := Option.some.inj he
      subst r
      exact Head3.n027
  | n016 =>
    rcases hb with rfl | rfl
    · rw [edge2_012] at he
      have hr : ⟨11, 7, 16, 11⟩ = r := Option.some.inj he
      subst r
      exact Head3.n028
    · rw [edge2_013] at he
      have hr : ⟨11, 7, 16, 12⟩ = r := Option.some.inj he
      subst r
      exact Head3.n029
  | n017 =>
    rcases hb with rfl | rfl
    · rw [edge2_014] at he
      have hr : ⟨11, 7, 16, 13⟩ = r := Option.some.inj he
      subst r
      exact Head3.n030
    · rw [edge2_015] at he
      have hr : ⟨11, 7, 16, 14⟩ = r := Option.some.inj he
      subst r
      exact Head3.n031
  | n018 =>
    rcases hb with rfl | rfl
    · rw [edge2_016] at he
      have hr : ⟨11, 7, 16, 15⟩ = r := Option.some.inj he
      subst r
      exact Head3.n032
    · rw [edge2_017] at he
      have hr : ⟨11, 7, 16, 16⟩ = r := Option.some.inj he
      subst r
      exact Head3.n033
  | n019 =>
    rcases hb with rfl | rfl
    · rw [edge2_020] at he
      have hr : ⟨11, 7, 16, 17⟩ = r := Option.some.inj he
      subst r
      exact Head3.n034
    · rw [edge2_021] at he
      have hr : ⟨11, 7, 16, 18⟩ = r := Option.some.inj he
      subst r
      exact Head3.n035

private theorem head_step3
    (x : Nat) (q r : Quad) (b : Nat)
    (hrow : Head3 x q) (hb : b = 0 ∨ b = 1)
    (he : hop3 q b = some r) : Head4 x r := by
  cases hrow with
  | n000 =>
    rcases hb with rfl | rfl
    · rw [edge3_000] at he
      have hr : ⟨2, 9, 14, 7⟩ = r := Option.some.inj he
      subst r
      exact Head4.n000
    · rw [edge3_001] at he
      have hr : ⟨2, 9, 14, 7⟩ = r := Option.some.inj he
      subst r
      exact Head4.n000
  | n001 =>
    rcases hb with rfl | rfl
    · rw [edge3_002] at he
      have hr : ⟨2, 9, 14, 8⟩ = r := Option.some.inj he
      subst r
      exact Head4.n001
    · rw [edge3_003] at he
      have hr : ⟨2, 9, 14, 8⟩ = r := Option.some.inj he
      subst r
      exact Head4.n001
  | n002 =>
    rcases hb with rfl | rfl
    · rw [edge3_004] at he
      have hr : ⟨2, 9, 14, 9⟩ = r := Option.some.inj he
      subst r
      exact Head4.n002
    · rw [edge3_005] at he
      have hr : ⟨2, 9, 14, 9⟩ = r := Option.some.inj he
      subst r
      exact Head4.n002
  | n003 =>
    rcases hb with rfl | rfl
    · rw [edge3_006] at he
      have hr : ⟨2, 9, 14, 10⟩ = r := Option.some.inj he
      subst r
      exact Head4.n003
    · rw [edge3_007] at he
      have hr : ⟨2, 9, 14, 10⟩ = r := Option.some.inj he
      subst r
      exact Head4.n003
  | n004 =>
    rcases hb with rfl | rfl
    · rw [edge3_008] at he
      have hr : ⟨2, 9, 14, 11⟩ = r := Option.some.inj he
      subst r
      exact Head4.n004
    · rw [edge3_009] at he
      have hr : ⟨2, 9, 14, 11⟩ = r := Option.some.inj he
      subst r
      exact Head4.n004
  | n005 =>
    rcases hb with rfl | rfl
    · rw [edge3_010] at he
      have hr : ⟨2, 9, 14, 12⟩ = r := Option.some.inj he
      subst r
      exact Head4.n005
    · rw [edge3_011] at he
      have hr : ⟨2, 9, 14, 12⟩ = r := Option.some.inj he
      subst r
      exact Head4.n005
  | n006 =>
    rcases hb with rfl | rfl
    · rw [edge3_012] at he
      have hr : ⟨2, 9, 14, 13⟩ = r := Option.some.inj he
      subst r
      exact Head4.n006
    · rw [edge3_013] at he
      have hr : ⟨2, 9, 14, 13⟩ = r := Option.some.inj he
      subst r
      exact Head4.n006
  | n007 =>
    rcases hb with rfl | rfl
    · rw [edge3_014] at he
      have hr : ⟨2, 9, 14, 14⟩ = r := Option.some.inj he
      subst r
      exact Head4.n007
    · rw [edge3_015] at he
      have hr : ⟨2, 9, 14, 14⟩ = r := Option.some.inj he
      subst r
      exact Head4.n007
  | n008 =>
    rcases hb with rfl | rfl
    · rw [edge3_016] at he
      have hr : ⟨2, 9, 14, 15⟩ = r := Option.some.inj he
      subst r
      exact Head4.n008
    · rw [edge3_017] at he
      have hr : ⟨2, 9, 14, 15⟩ = r := Option.some.inj he
      subst r
      exact Head4.n008
  | n009 =>
    rcases hb with rfl | rfl
    · rw [edge3_018] at he
      have hr : ⟨2, 9, 14, 6⟩ = r := Option.some.inj he
      subst r
      exact Head4.n009
    · rw [edge3_019] at he
      have hr : ⟨2, 9, 14, 7⟩ = r := Option.some.inj he
      subst r
      exact Head4.n010
  | n010 =>
    rcases hb with rfl | rfl
    · rw [edge3_020] at he
      have hr : ⟨2, 9, 14, 8⟩ = r := Option.some.inj he
      subst r
      exact Head4.n011
    · rw [edge3_021] at he
      have hr : ⟨2, 9, 14, 8⟩ = r := Option.some.inj he
      subst r
      exact Head4.n011
  | n011 =>
    rcases hb with rfl | rfl
    · rw [edge3_022] at he
      have hr : ⟨2, 9, 14, 9⟩ = r := Option.some.inj he
      subst r
      exact Head4.n012
    · rw [edge3_023] at he
      have hr : ⟨2, 9, 14, 9⟩ = r := Option.some.inj he
      subst r
      exact Head4.n012
  | n012 =>
    rcases hb with rfl | rfl
    · rw [edge3_024] at he
      have hr : ⟨2, 9, 14, 10⟩ = r := Option.some.inj he
      subst r
      exact Head4.n013
    · rw [edge3_025] at he
      have hr : ⟨2, 9, 14, 10⟩ = r := Option.some.inj he
      subst r
      exact Head4.n013
  | n013 =>
    rcases hb with rfl | rfl
    · rw [edge3_026] at he
      have hr : ⟨2, 9, 14, 11⟩ = r := Option.some.inj he
      subst r
      exact Head4.n014
    · rw [edge3_027] at he
      have hr : ⟨2, 9, 14, 11⟩ = r := Option.some.inj he
      subst r
      exact Head4.n014
  | n014 =>
    rcases hb with rfl | rfl
    · rw [edge3_028] at he
      have hr : ⟨2, 9, 14, 12⟩ = r := Option.some.inj he
      subst r
      exact Head4.n015
    · rw [edge3_029] at he
      have hr : ⟨2, 9, 14, 12⟩ = r := Option.some.inj he
      subst r
      exact Head4.n015
  | n015 =>
    rcases hb with rfl | rfl
    · rw [edge3_030] at he
      have hr : ⟨2, 9, 14, 13⟩ = r := Option.some.inj he
      subst r
      exact Head4.n016
    · rw [edge3_031] at he
      have hr : ⟨2, 9, 14, 13⟩ = r := Option.some.inj he
      subst r
      exact Head4.n016
  | n016 =>
    rcases hb with rfl | rfl
    · rw [edge3_032] at he
      have hr : ⟨2, 9, 14, 14⟩ = r := Option.some.inj he
      subst r
      exact Head4.n017
    · rw [edge3_033] at he
      have hr : ⟨2, 9, 14, 14⟩ = r := Option.some.inj he
      subst r
      exact Head4.n017
  | n017 =>
    rcases hb with rfl | rfl
    · rw [edge3_000] at he
      have hr : ⟨2, 9, 14, 7⟩ = r := Option.some.inj he
      subst r
      exact Head4.n018
    · rw [edge3_001] at he
      have hr : ⟨2, 9, 14, 7⟩ = r := Option.some.inj he
      subst r
      exact Head4.n018
  | n018 =>
    rcases hb with rfl | rfl
    · rw [edge3_002] at he
      have hr : ⟨2, 9, 14, 8⟩ = r := Option.some.inj he
      subst r
      exact Head4.n019
    · rw [edge3_003] at he
      have hr : ⟨2, 9, 14, 8⟩ = r := Option.some.inj he
      subst r
      exact Head4.n019
  | n019 =>
    rcases hb with rfl | rfl
    · rw [edge3_004] at he
      have hr : ⟨2, 9, 14, 9⟩ = r := Option.some.inj he
      subst r
      exact Head4.n020
    · rw [edge3_005] at he
      have hr : ⟨2, 9, 14, 9⟩ = r := Option.some.inj he
      subst r
      exact Head4.n020
  | n020 =>
    rcases hb with rfl | rfl
    · rw [edge3_006] at he
      have hr : ⟨2, 9, 14, 10⟩ = r := Option.some.inj he
      subst r
      exact Head4.n021
    · rw [edge3_007] at he
      have hr : ⟨2, 9, 14, 10⟩ = r := Option.some.inj he
      subst r
      exact Head4.n021
  | n021 =>
    rcases hb with rfl | rfl
    · rw [edge3_008] at he
      have hr : ⟨2, 9, 14, 11⟩ = r := Option.some.inj he
      subst r
      exact Head4.n022
    · rw [edge3_009] at he
      have hr : ⟨2, 9, 14, 11⟩ = r := Option.some.inj he
      subst r
      exact Head4.n022
  | n022 =>
    rcases hb with rfl | rfl
    · rw [edge3_010] at he
      have hr : ⟨2, 9, 14, 12⟩ = r := Option.some.inj he
      subst r
      exact Head4.n023
    · rw [edge3_011] at he
      have hr : ⟨2, 9, 14, 12⟩ = r := Option.some.inj he
      subst r
      exact Head4.n023
  | n023 =>
    rcases hb with rfl | rfl
    · rw [edge3_012] at he
      have hr : ⟨2, 9, 14, 13⟩ = r := Option.some.inj he
      subst r
      exact Head4.n024
    · rw [edge3_013] at he
      have hr : ⟨2, 9, 14, 13⟩ = r := Option.some.inj he
      subst r
      exact Head4.n024
  | n024 =>
    rcases hb with rfl | rfl
    · rw [edge3_014] at he
      have hr : ⟨2, 9, 14, 14⟩ = r := Option.some.inj he
      subst r
      exact Head4.n025
    · rw [edge3_015] at he
      have hr : ⟨2, 9, 14, 14⟩ = r := Option.some.inj he
      subst r
      exact Head4.n025
  | n025 =>
    rcases hb with rfl | rfl
    · rw [edge3_016] at he
      have hr : ⟨2, 9, 14, 15⟩ = r := Option.some.inj he
      subst r
      exact Head4.n026
    · rw [edge3_017] at he
      have hr : ⟨2, 9, 14, 15⟩ = r := Option.some.inj he
      subst r
      exact Head4.n026
  | n026 =>
    rcases hb with rfl | rfl
    · rw [edge3_018] at he
      have hr : ⟨2, 9, 14, 6⟩ = r := Option.some.inj he
      subst r
      exact Head4.n027
    · rw [edge3_019] at he
      have hr : ⟨2, 9, 14, 7⟩ = r := Option.some.inj he
      subst r
      exact Head4.n028
  | n027 =>
    rcases hb with rfl | rfl
    · rw [edge3_020] at he
      have hr : ⟨2, 9, 14, 8⟩ = r := Option.some.inj he
      subst r
      exact Head4.n029
    · rw [edge3_021] at he
      have hr : ⟨2, 9, 14, 8⟩ = r := Option.some.inj he
      subst r
      exact Head4.n029
  | n028 =>
    rcases hb with rfl | rfl
    · rw [edge3_022] at he
      have hr : ⟨2, 9, 14, 9⟩ = r := Option.some.inj he
      subst r
      exact Head4.n030
    · rw [edge3_023] at he
      have hr : ⟨2, 9, 14, 9⟩ = r := Option.some.inj he
      subst r
      exact Head4.n030
  | n029 =>
    rcases hb with rfl | rfl
    · rw [edge3_024] at he
      have hr : ⟨2, 9, 14, 10⟩ = r := Option.some.inj he
      subst r
      exact Head4.n031
    · rw [edge3_025] at he
      have hr : ⟨2, 9, 14, 10⟩ = r := Option.some.inj he
      subst r
      exact Head4.n031
  | n030 =>
    rcases hb with rfl | rfl
    · rw [edge3_026] at he
      have hr : ⟨2, 9, 14, 11⟩ = r := Option.some.inj he
      subst r
      exact Head4.n032
    · rw [edge3_027] at he
      have hr : ⟨2, 9, 14, 11⟩ = r := Option.some.inj he
      subst r
      exact Head4.n032
  | n031 =>
    rcases hb with rfl | rfl
    · rw [edge3_028] at he
      have hr : ⟨2, 9, 14, 12⟩ = r := Option.some.inj he
      subst r
      exact Head4.n033
    · rw [edge3_029] at he
      have hr : ⟨2, 9, 14, 12⟩ = r := Option.some.inj he
      subst r
      exact Head4.n033
  | n032 =>
    rcases hb with rfl | rfl
    · rw [edge3_030] at he
      have hr : ⟨2, 9, 14, 13⟩ = r := Option.some.inj he
      subst r
      exact Head4.n034
    · rw [edge3_031] at he
      have hr : ⟨2, 9, 14, 13⟩ = r := Option.some.inj he
      subst r
      exact Head4.n034
  | n033 =>
    rcases hb with rfl | rfl
    · rw [edge3_032] at he
      have hr : ⟨2, 9, 14, 14⟩ = r := Option.some.inj he
      subst r
      exact Head4.n035
    · rw [edge3_033] at he
      have hr : ⟨2, 9, 14, 14⟩ = r := Option.some.inj he
      subst r
      exact Head4.n035
  | n034 =>
    rcases hb with rfl | rfl
    · rw [edge3_034] at he
      have hr : ⟨2, 9, 14, 15⟩ = r := Option.some.inj he
      subst r
      exact Head4.n036
    · rw [edge3_035] at he
      have hr : ⟨2, 9, 14, 15⟩ = r := Option.some.inj he
      subst r
      exact Head4.n036
  | n035 =>
    rcases hb with rfl | rfl
    · rw [edge3_036] at he
      have hr : ⟨2, 9, 14, 16⟩ = r := Option.some.inj he
      subst r
      exact Head4.n037
    · rw [edge3_037] at he
      have hr : ⟨2, 9, 14, 16⟩ = r := Option.some.inj he
      subst r
      exact Head4.n037

private theorem head_step4
    (x : Nat) (q r : Quad) (b : Nat)
    (hrow : Head4 x q) (hb : b = 0 ∨ b = 1)
    (he : hop4 q b = some r) : Head5 x r := by
  cases hrow with
  | n000 =>
    rcases hb with rfl | rfl
    · rw [edge4_000] at he
      cases he
    · rw [edge4_001] at he
      cases he
  | n001 =>
    rcases hb with rfl | rfl
    · rw [edge4_002] at he
      cases he
    · rw [edge4_003] at he
      cases he
  | n002 =>
    rcases hb with rfl | rfl
    · rw [edge4_004] at he
      cases he
    · rw [edge4_005] at he
      have hr : ⟨5, 9, 9, 0⟩ = r := Option.some.inj he
      subst r
      exact Head5.n000
  | n003 =>
    rcases hb with rfl | rfl
    · rw [edge4_006] at he
      have hr : ⟨5, 9, 9, 1⟩ = r := Option.some.inj he
      subst r
      exact Head5.n001
    · rw [edge4_007] at he
      have hr : ⟨5, 9, 9, 2⟩ = r := Option.some.inj he
      subst r
      exact Head5.n002
  | n004 =>
    rcases hb with rfl | rfl
    · rw [edge4_008] at he
      have hr : ⟨5, 9, 9, 3⟩ = r := Option.some.inj he
      subst r
      exact Head5.n003
    · rw [edge4_009] at he
      have hr : ⟨5, 9, 9, 4⟩ = r := Option.some.inj he
      subst r
      exact Head5.n004
  | n005 =>
    rcases hb with rfl | rfl
    · rw [edge4_010] at he
      have hr : ⟨5, 9, 9, 5⟩ = r := Option.some.inj he
      subst r
      exact Head5.n005
    · rw [edge4_011] at he
      have hr : ⟨5, 9, 9, 6⟩ = r := Option.some.inj he
      subst r
      exact Head5.n006
  | n006 =>
    rcases hb with rfl | rfl
    · rw [edge4_012] at he
      have hr : ⟨5, 9, 9, 7⟩ = r := Option.some.inj he
      subst r
      exact Head5.n007
    · rw [edge4_013] at he
      have hr : ⟨5, 9, 9, 8⟩ = r := Option.some.inj he
      subst r
      exact Head5.n008
  | n007 =>
    rcases hb with rfl | rfl
    · rw [edge4_014] at he
      have hr : ⟨5, 9, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Head5.n009
    · rw [edge4_015] at he
      have hr : ⟨5, 9, 9, 10⟩ = r := Option.some.inj he
      subst r
      exact Head5.n010
  | n008 =>
    rcases hb with rfl | rfl
    · rw [edge4_016] at he
      have hr : ⟨5, 9, 9, 11⟩ = r := Option.some.inj he
      subst r
      exact Head5.n011
    · rw [edge4_017] at he
      have hr : ⟨5, 9, 9, 12⟩ = r := Option.some.inj he
      subst r
      exact Head5.n012
  | n009 =>
    rcases hb with rfl | rfl
    · rw [edge4_018] at he
      cases he
    · rw [edge4_019] at he
      cases he
  | n010 =>
    rcases hb with rfl | rfl
    · rw [edge4_000] at he
      cases he
    · rw [edge4_001] at he
      cases he
  | n011 =>
    rcases hb with rfl | rfl
    · rw [edge4_002] at he
      cases he
    · rw [edge4_003] at he
      cases he
  | n012 =>
    rcases hb with rfl | rfl
    · rw [edge4_004] at he
      cases he
    · rw [edge4_005] at he
      have hr : ⟨5, 9, 9, 0⟩ = r := Option.some.inj he
      subst r
      exact Head5.n013
  | n013 =>
    rcases hb with rfl | rfl
    · rw [edge4_006] at he
      have hr : ⟨5, 9, 9, 1⟩ = r := Option.some.inj he
      subst r
      exact Head5.n014
    · rw [edge4_007] at he
      have hr : ⟨5, 9, 9, 2⟩ = r := Option.some.inj he
      subst r
      exact Head5.n015
  | n014 =>
    rcases hb with rfl | rfl
    · rw [edge4_008] at he
      have hr : ⟨5, 9, 9, 3⟩ = r := Option.some.inj he
      subst r
      exact Head5.n016
    · rw [edge4_009] at he
      have hr : ⟨5, 9, 9, 4⟩ = r := Option.some.inj he
      subst r
      exact Head5.n017
  | n015 =>
    rcases hb with rfl | rfl
    · rw [edge4_010] at he
      have hr : ⟨5, 9, 9, 5⟩ = r := Option.some.inj he
      subst r
      exact Head5.n018
    · rw [edge4_011] at he
      have hr : ⟨5, 9, 9, 6⟩ = r := Option.some.inj he
      subst r
      exact Head5.n019
  | n016 =>
    rcases hb with rfl | rfl
    · rw [edge4_012] at he
      have hr : ⟨5, 9, 9, 7⟩ = r := Option.some.inj he
      subst r
      exact Head5.n020
    · rw [edge4_013] at he
      have hr : ⟨5, 9, 9, 8⟩ = r := Option.some.inj he
      subst r
      exact Head5.n021
  | n017 =>
    rcases hb with rfl | rfl
    · rw [edge4_014] at he
      have hr : ⟨5, 9, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Head5.n022
    · rw [edge4_015] at he
      have hr : ⟨5, 9, 9, 10⟩ = r := Option.some.inj he
      subst r
      exact Head5.n023
  | n018 =>
    rcases hb with rfl | rfl
    · rw [edge4_000] at he
      cases he
    · rw [edge4_001] at he
      cases he
  | n019 =>
    rcases hb with rfl | rfl
    · rw [edge4_002] at he
      cases he
    · rw [edge4_003] at he
      cases he
  | n020 =>
    rcases hb with rfl | rfl
    · rw [edge4_004] at he
      cases he
    · rw [edge4_005] at he
      have hr : ⟨5, 9, 9, 0⟩ = r := Option.some.inj he
      subst r
      exact Head5.n024
  | n021 =>
    rcases hb with rfl | rfl
    · rw [edge4_006] at he
      have hr : ⟨5, 9, 9, 1⟩ = r := Option.some.inj he
      subst r
      exact Head5.n025
    · rw [edge4_007] at he
      have hr : ⟨5, 9, 9, 2⟩ = r := Option.some.inj he
      subst r
      exact Head5.n026
  | n022 =>
    rcases hb with rfl | rfl
    · rw [edge4_008] at he
      have hr : ⟨5, 9, 9, 3⟩ = r := Option.some.inj he
      subst r
      exact Head5.n027
    · rw [edge4_009] at he
      have hr : ⟨5, 9, 9, 4⟩ = r := Option.some.inj he
      subst r
      exact Head5.n028
  | n023 =>
    rcases hb with rfl | rfl
    · rw [edge4_010] at he
      have hr : ⟨5, 9, 9, 5⟩ = r := Option.some.inj he
      subst r
      exact Head5.n029
    · rw [edge4_011] at he
      have hr : ⟨5, 9, 9, 6⟩ = r := Option.some.inj he
      subst r
      exact Head5.n030
  | n024 =>
    rcases hb with rfl | rfl
    · rw [edge4_012] at he
      have hr : ⟨5, 9, 9, 7⟩ = r := Option.some.inj he
      subst r
      exact Head5.n031
    · rw [edge4_013] at he
      have hr : ⟨5, 9, 9, 8⟩ = r := Option.some.inj he
      subst r
      exact Head5.n032
  | n025 =>
    rcases hb with rfl | rfl
    · rw [edge4_014] at he
      have hr : ⟨5, 9, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Head5.n033
    · rw [edge4_015] at he
      have hr : ⟨5, 9, 9, 10⟩ = r := Option.some.inj he
      subst r
      exact Head5.n034
  | n026 =>
    rcases hb with rfl | rfl
    · rw [edge4_016] at he
      have hr : ⟨5, 9, 9, 11⟩ = r := Option.some.inj he
      subst r
      exact Head5.n035
    · rw [edge4_017] at he
      have hr : ⟨5, 9, 9, 12⟩ = r := Option.some.inj he
      subst r
      exact Head5.n036
  | n027 =>
    rcases hb with rfl | rfl
    · rw [edge4_018] at he
      cases he
    · rw [edge4_019] at he
      cases he
  | n028 =>
    rcases hb with rfl | rfl
    · rw [edge4_000] at he
      cases he
    · rw [edge4_001] at he
      cases he
  | n029 =>
    rcases hb with rfl | rfl
    · rw [edge4_002] at he
      cases he
    · rw [edge4_003] at he
      cases he
  | n030 =>
    rcases hb with rfl | rfl
    · rw [edge4_004] at he
      cases he
    · rw [edge4_005] at he
      have hr : ⟨5, 9, 9, 0⟩ = r := Option.some.inj he
      subst r
      exact Head5.n037
  | n031 =>
    rcases hb with rfl | rfl
    · rw [edge4_006] at he
      have hr : ⟨5, 9, 9, 1⟩ = r := Option.some.inj he
      subst r
      exact Head5.n038
    · rw [edge4_007] at he
      have hr : ⟨5, 9, 9, 2⟩ = r := Option.some.inj he
      subst r
      exact Head5.n039
  | n032 =>
    rcases hb with rfl | rfl
    · rw [edge4_008] at he
      have hr : ⟨5, 9, 9, 3⟩ = r := Option.some.inj he
      subst r
      exact Head5.n040
    · rw [edge4_009] at he
      have hr : ⟨5, 9, 9, 4⟩ = r := Option.some.inj he
      subst r
      exact Head5.n041
  | n033 =>
    rcases hb with rfl | rfl
    · rw [edge4_010] at he
      have hr : ⟨5, 9, 9, 5⟩ = r := Option.some.inj he
      subst r
      exact Head5.n042
    · rw [edge4_011] at he
      have hr : ⟨5, 9, 9, 6⟩ = r := Option.some.inj he
      subst r
      exact Head5.n043
  | n034 =>
    rcases hb with rfl | rfl
    · rw [edge4_012] at he
      have hr : ⟨5, 9, 9, 7⟩ = r := Option.some.inj he
      subst r
      exact Head5.n044
    · rw [edge4_013] at he
      have hr : ⟨5, 9, 9, 8⟩ = r := Option.some.inj he
      subst r
      exact Head5.n045
  | n035 =>
    rcases hb with rfl | rfl
    · rw [edge4_014] at he
      have hr : ⟨5, 9, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Head5.n046
    · rw [edge4_015] at he
      have hr : ⟨5, 9, 9, 10⟩ = r := Option.some.inj he
      subst r
      exact Head5.n047
  | n036 =>
    rcases hb with rfl | rfl
    · rw [edge4_016] at he
      have hr : ⟨5, 9, 9, 11⟩ = r := Option.some.inj he
      subst r
      exact Head5.n048
    · rw [edge4_017] at he
      have hr : ⟨5, 9, 9, 12⟩ = r := Option.some.inj he
      subst r
      exact Head5.n049
  | n037 =>
    rcases hb with rfl | rfl
    · rw [edge4_020] at he
      have hr : ⟨5, 9, 9, 13⟩ = r := Option.some.inj he
      subst r
      exact Head5.n050
    · rw [edge4_021] at he
      have hr : ⟨5, 9, 9, 14⟩ = r := Option.some.inj he
      subst r
      exact Head5.n051

private theorem head_step5
    (x : Nat) (q r : Quad) (b : Nat)
    (hrow : Head5 x q) (hb : b = 0 ∨ b = 1)
    (he : hop5 q b = some r) : Head6 x r := by
  cases hrow with
  | n000 =>
    rcases hb with rfl | rfl
    · rw [edge5_000] at he
      cases he
    · rw [edge5_001] at he
      cases he
  | n001 =>
    rcases hb with rfl | rfl
    · rw [edge5_002] at he
      cases he
    · rw [edge5_003] at he
      cases he
  | n002 =>
    rcases hb with rfl | rfl
    · rw [edge5_004] at he
      cases he
    · rw [edge5_005] at he
      cases he
  | n003 =>
    rcases hb with rfl | rfl
    · rw [edge5_006] at he
      cases he
    · rw [edge5_007] at he
      cases he
  | n004 =>
    rcases hb with rfl | rfl
    · rw [edge5_008] at he
      cases he
    · rw [edge5_009] at he
      cases he
  | n005 =>
    rcases hb with rfl | rfl
    · rw [edge5_010] at he
      cases he
    · rw [edge5_011] at he
      cases he
  | n006 =>
    rcases hb with rfl | rfl
    · rw [edge5_012] at he
      cases he
    · rw [edge5_013] at he
      cases he
  | n007 =>
    rcases hb with rfl | rfl
    · rw [edge5_014] at he
      cases he
    · rw [edge5_015] at he
      cases he
  | n008 =>
    rcases hb with rfl | rfl
    · rw [edge5_016] at he
      cases he
    · rw [edge5_017] at he
      cases he
  | n009 =>
    rcases hb with rfl | rfl
    · rw [edge5_018] at he
      cases he
    · rw [edge5_019] at he
      have hr : ⟨11, 9, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Head6.n000
  | n010 =>
    rcases hb with rfl | rfl
    · rw [edge5_020] at he
      have hr : ⟨11, 9, 9, 0⟩ = r := Option.some.inj he
      subst r
      exact Head6.n001
    · rw [edge5_021] at he
      have hr : ⟨11, 9, 9, 1⟩ = r := Option.some.inj he
      subst r
      exact Head6.n002
  | n011 =>
    rcases hb with rfl | rfl
    · rw [edge5_022] at he
      have hr : ⟨11, 9, 9, 2⟩ = r := Option.some.inj he
      subst r
      exact Head6.n003
    · rw [edge5_023] at he
      have hr : ⟨11, 9, 9, 3⟩ = r := Option.some.inj he
      subst r
      exact Head6.n004
  | n012 =>
    rcases hb with rfl | rfl
    · rw [edge5_024] at he
      have hr : ⟨11, 9, 9, 4⟩ = r := Option.some.inj he
      subst r
      exact Head6.n005
    · rw [edge5_025] at he
      have hr : ⟨11, 9, 9, 5⟩ = r := Option.some.inj he
      subst r
      exact Head6.n006
  | n013 =>
    rcases hb with rfl | rfl
    · rw [edge5_000] at he
      cases he
    · rw [edge5_001] at he
      cases he
  | n014 =>
    rcases hb with rfl | rfl
    · rw [edge5_002] at he
      cases he
    · rw [edge5_003] at he
      cases he
  | n015 =>
    rcases hb with rfl | rfl
    · rw [edge5_004] at he
      cases he
    · rw [edge5_005] at he
      cases he
  | n016 =>
    rcases hb with rfl | rfl
    · rw [edge5_006] at he
      cases he
    · rw [edge5_007] at he
      cases he
  | n017 =>
    rcases hb with rfl | rfl
    · rw [edge5_008] at he
      cases he
    · rw [edge5_009] at he
      cases he
  | n018 =>
    rcases hb with rfl | rfl
    · rw [edge5_010] at he
      cases he
    · rw [edge5_011] at he
      cases he
  | n019 =>
    rcases hb with rfl | rfl
    · rw [edge5_012] at he
      cases he
    · rw [edge5_013] at he
      cases he
  | n020 =>
    rcases hb with rfl | rfl
    · rw [edge5_014] at he
      cases he
    · rw [edge5_015] at he
      cases he
  | n021 =>
    rcases hb with rfl | rfl
    · rw [edge5_016] at he
      cases he
    · rw [edge5_017] at he
      cases he
  | n022 =>
    rcases hb with rfl | rfl
    · rw [edge5_018] at he
      cases he
    · rw [edge5_019] at he
      have hr : ⟨11, 9, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Head6.n007
  | n023 =>
    rcases hb with rfl | rfl
    · rw [edge5_020] at he
      have hr : ⟨11, 9, 9, 0⟩ = r := Option.some.inj he
      subst r
      exact Head6.n008
    · rw [edge5_021] at he
      have hr : ⟨11, 9, 9, 1⟩ = r := Option.some.inj he
      subst r
      exact Head6.n009
  | n024 =>
    rcases hb with rfl | rfl
    · rw [edge5_000] at he
      cases he
    · rw [edge5_001] at he
      cases he
  | n025 =>
    rcases hb with rfl | rfl
    · rw [edge5_002] at he
      cases he
    · rw [edge5_003] at he
      cases he
  | n026 =>
    rcases hb with rfl | rfl
    · rw [edge5_004] at he
      cases he
    · rw [edge5_005] at he
      cases he
  | n027 =>
    rcases hb with rfl | rfl
    · rw [edge5_006] at he
      cases he
    · rw [edge5_007] at he
      cases he
  | n028 =>
    rcases hb with rfl | rfl
    · rw [edge5_008] at he
      cases he
    · rw [edge5_009] at he
      cases he
  | n029 =>
    rcases hb with rfl | rfl
    · rw [edge5_010] at he
      cases he
    · rw [edge5_011] at he
      cases he
  | n030 =>
    rcases hb with rfl | rfl
    · rw [edge5_012] at he
      cases he
    · rw [edge5_013] at he
      cases he
  | n031 =>
    rcases hb with rfl | rfl
    · rw [edge5_014] at he
      cases he
    · rw [edge5_015] at he
      cases he
  | n032 =>
    rcases hb with rfl | rfl
    · rw [edge5_016] at he
      cases he
    · rw [edge5_017] at he
      cases he
  | n033 =>
    rcases hb with rfl | rfl
    · rw [edge5_018] at he
      cases he
    · rw [edge5_019] at he
      have hr : ⟨11, 9, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Head6.n010
  | n034 =>
    rcases hb with rfl | rfl
    · rw [edge5_020] at he
      have hr : ⟨11, 9, 9, 0⟩ = r := Option.some.inj he
      subst r
      exact Head6.n011
    · rw [edge5_021] at he
      have hr : ⟨11, 9, 9, 1⟩ = r := Option.some.inj he
      subst r
      exact Head6.n012
  | n035 =>
    rcases hb with rfl | rfl
    · rw [edge5_022] at he
      have hr : ⟨11, 9, 9, 2⟩ = r := Option.some.inj he
      subst r
      exact Head6.n013
    · rw [edge5_023] at he
      have hr : ⟨11, 9, 9, 3⟩ = r := Option.some.inj he
      subst r
      exact Head6.n014
  | n036 =>
    rcases hb with rfl | rfl
    · rw [edge5_024] at he
      have hr : ⟨11, 9, 9, 4⟩ = r := Option.some.inj he
      subst r
      exact Head6.n015
    · rw [edge5_025] at he
      have hr : ⟨11, 9, 9, 5⟩ = r := Option.some.inj he
      subst r
      exact Head6.n016
  | n037 =>
    rcases hb with rfl | rfl
    · rw [edge5_000] at he
      cases he
    · rw [edge5_001] at he
      cases he
  | n038 =>
    rcases hb with rfl | rfl
    · rw [edge5_002] at he
      cases he
    · rw [edge5_003] at he
      cases he
  | n039 =>
    rcases hb with rfl | rfl
    · rw [edge5_004] at he
      cases he
    · rw [edge5_005] at he
      cases he
  | n040 =>
    rcases hb with rfl | rfl
    · rw [edge5_006] at he
      cases he
    · rw [edge5_007] at he
      cases he
  | n041 =>
    rcases hb with rfl | rfl
    · rw [edge5_008] at he
      cases he
    · rw [edge5_009] at he
      cases he
  | n042 =>
    rcases hb with rfl | rfl
    · rw [edge5_010] at he
      cases he
    · rw [edge5_011] at he
      cases he
  | n043 =>
    rcases hb with rfl | rfl
    · rw [edge5_012] at he
      cases he
    · rw [edge5_013] at he
      cases he
  | n044 =>
    rcases hb with rfl | rfl
    · rw [edge5_014] at he
      cases he
    · rw [edge5_015] at he
      cases he
  | n045 =>
    rcases hb with rfl | rfl
    · rw [edge5_016] at he
      cases he
    · rw [edge5_017] at he
      cases he
  | n046 =>
    rcases hb with rfl | rfl
    · rw [edge5_018] at he
      cases he
    · rw [edge5_019] at he
      have hr : ⟨11, 9, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Head6.n017
  | n047 =>
    rcases hb with rfl | rfl
    · rw [edge5_020] at he
      have hr : ⟨11, 9, 9, 0⟩ = r := Option.some.inj he
      subst r
      exact Head6.n018
    · rw [edge5_021] at he
      have hr : ⟨11, 9, 9, 1⟩ = r := Option.some.inj he
      subst r
      exact Head6.n019
  | n048 =>
    rcases hb with rfl | rfl
    · rw [edge5_022] at he
      have hr : ⟨11, 9, 9, 2⟩ = r := Option.some.inj he
      subst r
      exact Head6.n020
    · rw [edge5_023] at he
      have hr : ⟨11, 9, 9, 3⟩ = r := Option.some.inj he
      subst r
      exact Head6.n021
  | n049 =>
    rcases hb with rfl | rfl
    · rw [edge5_024] at he
      have hr : ⟨11, 9, 9, 4⟩ = r := Option.some.inj he
      subst r
      exact Head6.n022
    · rw [edge5_025] at he
      have hr : ⟨11, 9, 9, 5⟩ = r := Option.some.inj he
      subst r
      exact Head6.n023
  | n050 =>
    rcases hb with rfl | rfl
    · rw [edge5_026] at he
      have hr : ⟨11, 9, 9, 6⟩ = r := Option.some.inj he
      subst r
      exact Head6.n024
    · rw [edge5_027] at he
      have hr : ⟨11, 9, 9, 7⟩ = r := Option.some.inj he
      subst r
      exact Head6.n025
  | n051 =>
    rcases hb with rfl | rfl
    · rw [edge5_028] at he
      have hr : ⟨11, 9, 9, 8⟩ = r := Option.some.inj he
      subst r
      exact Head6.n026
    · rw [edge5_029] at he
      have hr : ⟨11, 9, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Head6.n027

private theorem tail_step6
    (v : Nat) (q r : Quad) (b : Nat)
    (hrow : Tail6 v q) (hb : b = 0 ∨ b = 1)
    (he : hop6 q b = some r) : Tail7 v r := by
  cases hrow with
  | n000 =>
    rcases hb with rfl | rfl
    · rw [edge6_000] at he
      have hr : ⟨2, 1, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n000
    · rw [edge6_001] at he
      have hr : ⟨2, 2, 0, 0⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n001
  | n001 =>
    rcases hb with rfl | rfl
    · rw [edge6_002] at he
      have hr : ⟨2, 1, 9, 10⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n002
    · rw [edge6_003] at he
      have hr : ⟨2, 1, 9, 10⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n002
  | n002 =>
    rcases hb with rfl | rfl
    · rw [edge6_004] at he
      have hr : ⟨2, 1, 9, 11⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n003
    · rw [edge6_005] at he
      have hr : ⟨2, 1, 9, 11⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n003
  | n003 =>
    rcases hb with rfl | rfl
    · rw [edge6_006] at he
      have hr : ⟨2, 1, 9, 12⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n004
    · rw [edge6_007] at he
      have hr : ⟨2, 1, 9, 12⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n004
  | n004 =>
    rcases hb with rfl | rfl
    · rw [edge6_008] at he
      have hr : ⟨2, 1, 9, 13⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n005
    · rw [edge6_009] at he
      have hr : ⟨2, 1, 9, 13⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n005
  | n005 =>
    rcases hb with rfl | rfl
    · rw [edge6_010] at he
      have hr : ⟨2, 1, 9, 14⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n006
    · rw [edge6_011] at he
      have hr : ⟨2, 1, 9, 14⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n006
  | n006 =>
    rcases hb with rfl | rfl
    · rw [edge6_012] at he
      have hr : ⟨2, 1, 9, 15⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n007
    · rw [edge6_013] at he
      have hr : ⟨2, 1, 9, 15⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n007
  | n007 =>
    rcases hb with rfl | rfl
    · rw [edge6_014] at he
      have hr : ⟨2, 1, 9, 16⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n008
    · rw [edge6_015] at he
      have hr : ⟨2, 1, 9, 16⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n008
  | n008 =>
    rcases hb with rfl | rfl
    · rw [edge6_016] at he
      have hr : ⟨2, 1, 9, 17⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n009
    · rw [edge6_017] at he
      have hr : ⟨2, 1, 9, 17⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n009
  | n009 =>
    rcases hb with rfl | rfl
    · rw [edge6_018] at he
      have hr : ⟨2, 1, 9, 18⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n010
    · rw [edge6_019] at he
      have hr : ⟨2, 1, 9, 18⟩ = r := Option.some.inj he
      subst r
      exact Tail7.n010

private theorem tail_step7
    (v : Nat) (q r : Quad) (b : Nat)
    (hrow : Tail7 v q) (hb : b = 0 ∨ b = 1)
    (he : hop7 q b = some r) : Tail8 v r := by
  cases hrow with
  | n000 =>
    rcases hb with rfl | rfl
    · rw [edge7_000] at he
      have hr : ⟨4, 2, 18, 18⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n000
    · rw [edge7_001] at he
      have hr : ⟨4, 3, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n001
  | n001 =>
    rcases hb with rfl | rfl
    · rw [edge7_002] at he
      have hr : ⟨4, 4, 0, 0⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n002
    · rw [edge7_003] at he
      have hr : ⟨4, 4, 0, 1⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n003
  | n002 =>
    rcases hb with rfl | rfl
    · rw [edge7_004] at he
      have hr : ⟨4, 3, 9, 0⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n004
    · rw [edge7_005] at he
      have hr : ⟨4, 3, 9, 1⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n005
  | n003 =>
    rcases hb with rfl | rfl
    · rw [edge7_006] at he
      have hr : ⟨4, 3, 9, 2⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n006
    · rw [edge7_007] at he
      have hr : ⟨4, 3, 9, 3⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n007
  | n004 =>
    rcases hb with rfl | rfl
    · rw [edge7_008] at he
      have hr : ⟨4, 3, 9, 4⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n008
    · rw [edge7_009] at he
      have hr : ⟨4, 3, 9, 5⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n009
  | n005 =>
    rcases hb with rfl | rfl
    · rw [edge7_010] at he
      have hr : ⟨4, 3, 9, 6⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n010
    · rw [edge7_011] at he
      have hr : ⟨4, 3, 9, 7⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n011
  | n006 =>
    rcases hb with rfl | rfl
    · rw [edge7_012] at he
      have hr : ⟨4, 3, 9, 8⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n012
    · rw [edge7_013] at he
      have hr : ⟨4, 3, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n013
  | n007 =>
    rcases hb with rfl | rfl
    · rw [edge7_014] at he
      have hr : ⟨4, 3, 9, 10⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n014
    · rw [edge7_015] at he
      have hr : ⟨4, 3, 9, 11⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n015
  | n008 =>
    rcases hb with rfl | rfl
    · rw [edge7_016] at he
      have hr : ⟨4, 3, 9, 12⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n016
    · rw [edge7_017] at he
      have hr : ⟨4, 3, 9, 13⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n017
  | n009 =>
    rcases hb with rfl | rfl
    · rw [edge7_018] at he
      have hr : ⟨4, 3, 9, 14⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n018
    · rw [edge7_019] at he
      have hr : ⟨4, 3, 9, 15⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n019
  | n010 =>
    rcases hb with rfl | rfl
    · rw [edge7_020] at he
      have hr : ⟨4, 3, 9, 16⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n020
    · rw [edge7_021] at he
      have hr : ⟨4, 3, 9, 17⟩ = r := Option.some.inj he
      subst r
      exact Tail8.n021

private theorem tail_step8
    (v : Nat) (q r : Quad) (b : Nat)
    (hrow : Tail8 v q) (hb : b = 0 ∨ b = 1)
    (he : hop8 q b = some r) : Tail9 v r := by
  cases hrow with
  | n000 =>
    rcases hb with rfl | rfl
    · rw [edge8_000] at he
      have hr : ⟨8, 5, 17, 17⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n000
    · rw [edge8_001] at he
      have hr : ⟨8, 5, 17, 18⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n001
  | n001 =>
    rcases hb with rfl | rfl
    · rw [edge8_002] at he
      have hr : ⟨8, 6, 18, 18⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n002
    · rw [edge8_003] at he
      have hr : ⟨8, 7, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n003
  | n002 =>
    rcases hb with rfl | rfl
    · rw [edge8_004] at he
      have hr : ⟨8, 8, 0, 0⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n004
    · rw [edge8_005] at he
      have hr : ⟨8, 8, 0, 1⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n005
  | n003 =>
    rcases hb with rfl | rfl
    · rw [edge8_006] at he
      have hr : ⟨8, 8, 0, 2⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n006
    · rw [edge8_007] at he
      have hr : ⟨8, 8, 0, 3⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n007
  | n004 =>
    rcases hb with rfl | rfl
    · rw [edge8_008] at he
      have hr : ⟨8, 6, 18, 0⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n008
    · rw [edge8_009] at he
      have hr : ⟨8, 6, 18, 1⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n009
  | n005 =>
    rcases hb with rfl | rfl
    · rw [edge8_010] at he
      have hr : ⟨8, 6, 18, 2⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n010
    · rw [edge8_011] at he
      have hr : ⟨8, 6, 18, 3⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n011
  | n006 =>
    rcases hb with rfl | rfl
    · rw [edge8_012] at he
      have hr : ⟨8, 6, 18, 4⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n012
    · rw [edge8_013] at he
      have hr : ⟨8, 6, 18, 5⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n013
  | n007 =>
    rcases hb with rfl | rfl
    · rw [edge8_014] at he
      have hr : ⟨8, 6, 18, 6⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n014
    · rw [edge8_015] at he
      have hr : ⟨8, 6, 18, 7⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n015
  | n008 =>
    rcases hb with rfl | rfl
    · rw [edge8_016] at he
      have hr : ⟨8, 6, 18, 8⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n016
    · rw [edge8_017] at he
      have hr : ⟨8, 6, 18, 9⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n017
  | n009 =>
    rcases hb with rfl | rfl
    · rw [edge8_018] at he
      have hr : ⟨8, 6, 18, 10⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n018
    · rw [edge8_019] at he
      have hr : ⟨8, 6, 18, 11⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n019
  | n010 =>
    rcases hb with rfl | rfl
    · rw [edge8_020] at he
      have hr : ⟨8, 6, 18, 12⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n020
    · rw [edge8_021] at he
      have hr : ⟨8, 6, 18, 13⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n021
  | n011 =>
    rcases hb with rfl | rfl
    · rw [edge8_022] at he
      have hr : ⟨8, 6, 18, 14⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n022
    · rw [edge8_023] at he
      have hr : ⟨8, 6, 18, 15⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n023
  | n012 =>
    rcases hb with rfl | rfl
    · rw [edge8_024] at he
      have hr : ⟨8, 6, 18, 16⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n024
    · rw [edge8_025] at he
      have hr : ⟨8, 6, 18, 17⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n025
  | n013 =>
    rcases hb with rfl | rfl
    · rw [edge8_002] at he
      have hr : ⟨8, 6, 18, 18⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n026
    · rw [edge8_003] at he
      have hr : ⟨8, 7, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n027
  | n014 =>
    rcases hb with rfl | rfl
    · rw [edge8_026] at he
      have hr : ⟨8, 7, 9, 0⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n028
    · rw [edge8_027] at he
      have hr : ⟨8, 7, 9, 1⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n029
  | n015 =>
    rcases hb with rfl | rfl
    · rw [edge8_028] at he
      have hr : ⟨8, 7, 9, 2⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n030
    · rw [edge8_029] at he
      have hr : ⟨8, 7, 9, 3⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n031
  | n016 =>
    rcases hb with rfl | rfl
    · rw [edge8_030] at he
      have hr : ⟨8, 7, 9, 4⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n032
    · rw [edge8_031] at he
      have hr : ⟨8, 7, 9, 5⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n033
  | n017 =>
    rcases hb with rfl | rfl
    · rw [edge8_032] at he
      have hr : ⟨8, 7, 9, 6⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n034
    · rw [edge8_033] at he
      have hr : ⟨8, 7, 9, 7⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n035
  | n018 =>
    rcases hb with rfl | rfl
    · rw [edge8_034] at he
      have hr : ⟨8, 7, 9, 8⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n036
    · rw [edge8_035] at he
      have hr : ⟨8, 7, 9, 9⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n037
  | n019 =>
    rcases hb with rfl | rfl
    · rw [edge8_036] at he
      have hr : ⟨8, 7, 9, 10⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n038
    · rw [edge8_037] at he
      have hr : ⟨8, 7, 9, 11⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n039
  | n020 =>
    rcases hb with rfl | rfl
    · rw [edge8_038] at he
      have hr : ⟨8, 7, 9, 12⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n040
    · rw [edge8_039] at he
      have hr : ⟨8, 7, 9, 13⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n041
  | n021 =>
    rcases hb with rfl | rfl
    · rw [edge8_040] at he
      have hr : ⟨8, 7, 9, 14⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n042
    · rw [edge8_041] at he
      have hr : ⟨8, 7, 9, 15⟩ = r := Option.some.inj he
      subst r
      exact Tail9.n043

private theorem initial_state :
    ∀ x : Fin 19, Head0 x.val ⟨7, 4, 9, x.val⟩ :=
  Fin.cases Head0.n000
    (Fin.cases Head0.n001
    (Fin.cases Head0.n002
    (Fin.cases Head0.n003
    (Fin.cases Head0.n004
    (Fin.cases Head0.n005
    (Fin.cases Head0.n006
    (Fin.cases Head0.n007
    (Fin.cases Head0.n008
    (Fin.cases Head0.n009
    (Fin.cases Head0.n010
    (Fin.cases Head0.n011
    (Fin.cases Head0.n012
    (Fin.cases Head0.n013
    (Fin.cases Head0.n014
    (Fin.cases Head0.n015
    (Fin.cases Head0.n016
    (Fin.cases Head0.n017
    (Fin.cases Head0.n018
    ((fun z : Fin 0 => Fin.elim0 z))))))))))))))))))))

private theorem head_finish (x : Nat) (q : Quad) (hrow : Head6 x q) :
    StartSupported x ∧ Tail6 q.d q := by
  cases hrow with
  | n000 => exact ⟨Or.inl rfl, Tail6.n000⟩
  | n001 => exact ⟨Or.inl rfl, Tail6.n001⟩
  | n002 => exact ⟨Or.inl rfl, Tail6.n002⟩
  | n003 => exact ⟨Or.inl rfl, Tail6.n003⟩
  | n004 => exact ⟨Or.inl rfl, Tail6.n004⟩
  | n005 => exact ⟨Or.inl rfl, Tail6.n005⟩
  | n006 => exact ⟨Or.inl rfl, Tail6.n006⟩
  | n007 => exact ⟨Or.inr (Or.inl rfl), Tail6.n000⟩
  | n008 => exact ⟨Or.inr (Or.inl rfl), Tail6.n001⟩
  | n009 => exact ⟨Or.inr (Or.inl rfl), Tail6.n002⟩
  | n010 => exact ⟨Or.inr (Or.inr (Or.inl rfl)), Tail6.n000⟩
  | n011 => exact ⟨Or.inr (Or.inr (Or.inl rfl)), Tail6.n001⟩
  | n012 => exact ⟨Or.inr (Or.inr (Or.inl rfl)), Tail6.n002⟩
  | n013 => exact ⟨Or.inr (Or.inr (Or.inl rfl)), Tail6.n003⟩
  | n014 => exact ⟨Or.inr (Or.inr (Or.inl rfl)), Tail6.n004⟩
  | n015 => exact ⟨Or.inr (Or.inr (Or.inl rfl)), Tail6.n005⟩
  | n016 => exact ⟨Or.inr (Or.inr (Or.inl rfl)), Tail6.n006⟩
  | n017 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Tail6.n000⟩
  | n018 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Tail6.n001⟩
  | n019 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Tail6.n002⟩
  | n020 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (rfl)))), Tail6.n003⟩
  | n021 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (rfl)))), Tail6.n004⟩
  | n022 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (rfl)))), Tail6.n005⟩
  | n023 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (rfl)))), Tail6.n006⟩
  | n024 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (rfl)))), Tail6.n007⟩
  | n025 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (rfl)))), Tail6.n008⟩
  | n026 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (rfl)))), Tail6.n009⟩
  | n027 => exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (rfl)))), Tail6.n000⟩

private theorem terminal_supported (v : Nat) (q : Quad)
    (hrow : Tail9 v q)
    (hlow : q.a ≤ 9 ∧ q.b ≤ 9 ∧ q.c ≤ 9 ∧ q.d ≤ 9) :
    EndSupported v := by
  cases hrow with
  | n000 =>
    have hn : ¬ (17 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n001 =>
    have hn : ¬ (17 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n002 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n003 => exact Or.inr (Or.inr (Or.inr (Or.inr (rfl))))
  | n004 => exact Or.inr (Or.inr (Or.inr (Or.inr (rfl))))
  | n005 => exact Or.inr (Or.inr (Or.inr (Or.inr (rfl))))
  | n006 => exact Or.inr (Or.inr (Or.inr (Or.inr (rfl))))
  | n007 => exact Or.inr (Or.inr (Or.inr (Or.inr (rfl))))
  | n008 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n009 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n010 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n011 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n012 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n013 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n014 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n015 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n016 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n017 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n018 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n019 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n020 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n021 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n022 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n023 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n024 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n025 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n026 =>
    have hn : ¬ (18 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.1)
  | n027 => exact Or.inl rfl
  | n028 => exact Or.inr (Or.inl rfl)
  | n029 => exact Or.inr (Or.inl rfl)
  | n030 => exact Or.inr (Or.inl rfl)
  | n031 => exact Or.inr (Or.inl rfl)
  | n032 => exact Or.inr (Or.inr (Or.inl rfl))
  | n033 => exact Or.inr (Or.inr (Or.inl rfl))
  | n034 => exact Or.inr (Or.inr (Or.inl rfl))
  | n035 => exact Or.inr (Or.inr (Or.inl rfl))
  | n036 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | n037 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | n038 =>
    have hn : ¬ (10 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.2)
  | n039 =>
    have hn : ¬ (11 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.2)
  | n040 =>
    have hn : ¬ (12 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.2)
  | n041 =>
    have hn : ¬ (13 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.2)
  | n042 =>
    have hn : ¬ (14 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.2)
  | n043 =>
    have hn : ¬ (15 ≤ 9) := by decide
    exact False.elim (hn hlow.2.2.2)

private theorem run9_sound (v : Nat) (q : Quad) (u : Nat)
    (hrow : Tail9 v q) (h : run9 v q = some u) : EndSupported u := by
  by_cases ht : q.a ≤ 9 ∧ q.b ≤ 9 ∧ q.c ≤ 9 ∧ q.d ≤ 9
  · rw [run9, if_pos ht] at h
    have hu : v = u := Option.some.inj h
    subst u
    exact terminal_supported v q hrow ht
  · rw [run9, if_neg ht] at h
    cases h

private theorem run8_sound (v : Nat) (q : Quad) (code u : Nat)
    (hrow : Tail8 v q) (h : run8 v q code = some u) : EndSupported u := by
  change (hop8 q (cut code 8)).bind (fun r => run9 v r) = some u at h
  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h
  exact run9_sound v r u
    (tail_step8 v q r (cut code 8) hrow (cut_binary code 8) he) htail

private theorem run7_sound (v : Nat) (q : Quad) (code u : Nat)
    (hrow : Tail7 v q) (h : run7 v q code = some u) : EndSupported u := by
  change (hop7 q (cut code 7)).bind (fun r => run8 v r code) = some u at h
  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h
  exact run8_sound v r code u
    (tail_step7 v q r (cut code 7) hrow (cut_binary code 7) he) htail

private theorem run6_sound (v : Nat) (q : Quad) (code u : Nat)
    (hrow : Tail6 v q) (h : run6 v q code = some u) : EndSupported u := by
  change (hop6 q (cut code 6)).bind (fun r => run7 v r code) = some u at h
  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h
  exact run7_sound v r code u
    (tail_step6 v q r (cut code 6) hrow (cut_binary code 6) he) htail

private theorem run5_sound (x : Nat) (q : Quad) (code u : Nat)
    (hrow : Head5 x q) (h : run5 q code = some u) :
    StartSupported x ∧ EndSupported u := by
  change (hop5 q (cut code 5)).bind (fun r => run6 r.d r code) = some u at h
  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h
  have hnext := head_step5 x q r (cut code 5) hrow (cut_binary code 5) he
  have hf := head_finish x r hnext
  exact ⟨hf.1, run6_sound r.d r code u hf.2 htail⟩

private theorem run4_sound (x : Nat) (q : Quad) (code u : Nat)
    (hrow : Head4 x q) (h : run4 q code = some u) :
    StartSupported x ∧ EndSupported u := by
  change (hop4 q (cut code 4)).bind (fun r => run5 r code) = some u at h
  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h
  exact run5_sound x r code u
    (head_step4 x q r (cut code 4) hrow (cut_binary code 4) he) htail

private theorem run3_sound (x : Nat) (q : Quad) (code u : Nat)
    (hrow : Head3 x q) (h : run3 q code = some u) :
    StartSupported x ∧ EndSupported u := by
  change (hop3 q (cut code 3)).bind (fun r => run4 r code) = some u at h
  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h
  exact run4_sound x r code u
    (head_step3 x q r (cut code 3) hrow (cut_binary code 3) he) htail

private theorem run2_sound (x : Nat) (q : Quad) (code u : Nat)
    (hrow : Head2 x q) (h : run2 q code = some u) :
    StartSupported x ∧ EndSupported u := by
  change (hop2 q (cut code 2)).bind (fun r => run3 r code) = some u at h
  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h
  exact run3_sound x r code u
    (head_step2 x q r (cut code 2) hrow (cut_binary code 2) he) htail

private theorem run1_sound (x : Nat) (q : Quad) (code u : Nat)
    (hrow : Head1 x q) (h : run1 q code = some u) :
    StartSupported x ∧ EndSupported u := by
  change (hop1 q (cut code 1)).bind (fun r => run2 r code) = some u at h
  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h
  exact run2_sound x r code u
    (head_step1 x q r (cut code 1) hrow (cut_binary code 1) he) htail

private theorem run0_sound (x : Nat) (q : Quad) (code u : Nat)
    (hrow : Head0 x q) (h : run0 q code = some u) :
    StartSupported x ∧ EndSupported u := by
  change (hop0 q (cut code 0)).bind (fun r => run1 r code) = some u at h
  obtain ⟨r, he, htail⟩ := Option.bind_eq_some.mp h
  exact run1_sound x r code u
    (head_step0 x q r (cut code 0) hrow (cut_binary code 0) he) htail

/-- Necessary support for every accepted direct scalar candidate.
This has no converse assertion about a complete word or the orbit of196. -/
theorem candidate_support
    (x : Fin 19) (code : Fin 512) (u : Nat)
    (h : candidate x.val code.val = some u) :
    (x.val = 2 ∨ x.val = 4 ∨ x.val = 6 ∨ x.val = 8 ∨ x.val = 9) ∧
    (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9) := by
  rw [candidate_runs] at h
  exact run0_sound x.val ⟨7, 4, 9, x.val⟩ code.val u (initial_state x) h

#print axioms candidate_support

end P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier
