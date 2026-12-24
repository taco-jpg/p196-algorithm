import P196.NeutralNineCap.RootThirdEncoding
import P196.NeutralNineCap.Root114Gate

/-! Source-only continuation of the checked seven-window root restriction.
Six clauses describe the fourth coefficient when the actual third and
penultimate coefficients are both1. No physical suffix table is reevaluated.
All fifteen Boolean bits remain bound to the same actual lap root.
-/
namespace NeutralNineCap.Root114Encoding

open NeutralNineCap.RootThirdEncoding (value5)

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Least-significant-bit-first mismatch with the integer1. -/
def oneMismatch (b0 b1 b2 b3 b4 : Bool) : Bool :=
  !b0 || b1 || b2 || b3 || b4

/-- Exact integer interpretation of the five literal mismatch clause. -/
theorem oneMismatch_false_iff (b0 b1 b2 b3 b4 : Bool) :
    oneMismatch b0 b1 b2 b3 b4=false ↔ value5 b0 b1 b2 b3 b4=1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Six clauses and no auxiliary variables. -/
def clauses (b0 b1 b2 b3 b4 : Bool) : List Bool :=
  [!b4, !b3 || b2, !b1 || b3, !b0 || b2,
   !b3 || b0 || b1, !b0 || !b1]

def accepted (b0 b1 b2 b3 b4 : Bool) : Bool :=
  (clauses b0 b1 b2 b3 b4).all id

theorem accepted_iff_alphabet (b0 b1 b2 b3 b4 : Bool) :
    accepted b0 b1 b2 b3 b4=true ↔ value5 b0 b1 b2 b3 b4∈[0,4,5,13,14] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- The same guard is disjoined into each of the six literal clauses. -/
def guardedClauses (g b0 b1 b2 b3 b4 : Bool) : List Bool :=
  [g || !b4, g || !b3 || b2, g || !b1 || b3, g || !b0 || b2,
   g || !b3 || b0 || b1, g || !b0 || !b1]

def guardedAccepted (g b0 b1 b2 b3 b4 : Bool) : Bool :=
  (guardedClauses g b0 b1 b2 b3 b4).all id

theorem guarded_iff (g b0 b1 b2 b3 b4 : Bool) :
    guardedAccepted g b0 b1 b2 b3 b4=true ↔
      (g=false → value5 b0 b1 b2 b3 b4∈[0,4,5,13,14]) := by
  cases g with
  | false =>
      simpa [guardedAccepted,guardedClauses,accepted,clauses] using
        accepted_iff_alphabet b0 b1 b2 b3 b4
  | true =>
      simp [guardedAccepted,guardedClauses]

private theorem or_false_parts (u v : Bool) (h : (u || v)=false) :
    u=false ∧ v=false := by
  cases u <;> cases v <;> simp_all

/-- Every actual original-neutral lap root satisfies the six guarded
clauses. The true terminal4 is derived from the complete return rather
than imposed as an additional model condition. -/
theorem returning_lap_root_guarded (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (a d x z : Nat)
    (hroot : Q (76*j.val)=P++[a,d,x,z])
    (a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 : Bool)
    (haBits : value5 a0 a1 a2 a3 a4=a)
    (hdBits : value5 d0 d1 d2 d3 d4=d)
    (hxBits : value5 x0 x1 x2 x3 x4=x) :
    guardedAccepted
      (oneMismatch d0 d1 d2 d3 d4 || oneMismatch x0 x1 x2 x3 x4)
      a0 a1 a2 a3 a4=true := by
  apply (guarded_iff _ a0 a1 a2 a3 a4).2
  intro hg
  obtain ⟨hd0,hx0⟩ := or_false_parts
    (oneMismatch d0 d1 d2 d3 d4) (oneMismatch x0 x1 x2 x3 x4) hg
  have hd1 : d=1 := by
    rw [←hdBits]
    exact (oneMismatch_false_iff d0 d1 d2 d3 d4).mp hd0
  have hx1 : x=1 := by
    rw [←hxBits]
    exact (oneMismatch_false_iff x0 x1 x2 x3 x4).mp hx0
  have hz : z=4 := (returning_neutral_lap_root_tail_options C Q h j
    (P++[a]) d x z (by
      simpa only [List.append_assoc,List.singleton_append] using hroot)).2.2
  have hp : Q (76*j.val)=P++[a,1,1,4] := by
    simpa only [hd1,hx1,hz] using hroot
  rw [haBits]
  exact Root114Gate.returning_neutral_lap_root_options C Q h j P a hp

/-- A literal-list interface for an appender using the original signed
variables. Expanding the guard contributes ten existing literals to
each clause; no auxiliary Boolean variable is needed. -/
theorem returning_lap_root_each_clause (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (a d x z : Nat)
    (hroot : Q (76*j.val)=P++[a,d,x,z])
    (a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 : Bool)
    (haBits : value5 a0 a1 a2 a3 a4=a)
    (hdBits : value5 d0 d1 d2 d3 d4=d)
    (hxBits : value5 x0 x1 x2 x3 x4=x) :
    ∀ clause ∈ guardedClauses
      (oneMismatch d0 d1 d2 d3 d4 || oneMismatch x0 x1 x2 x3 x4)
      a0 a1 a2 a3 a4, clause=true := by
  have hc := returning_lap_root_guarded C Q h j P a d x z hroot
    a0 a1 a2 a3 a4 d0 d1 d2 d3 d4 x0 x1 x2 x3 x4 haBits hdBits hxBits
  simpa only [guardedAccepted,List.all_eq_true] using hc

#print axioms oneMismatch_false_iff
#print axioms accepted_iff_alphabet
#print axioms guarded_iff
#print axioms returning_lap_root_guarded
#print axioms returning_lap_root_each_clause
end NeutralNineCap.Root114Encoding
