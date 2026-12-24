import P196.NeutralNineCap.RootOneGate

/-! Five exact Boolean clauses for the third-root alphabet.
This is the semantic projection for an appender to the original neutral-nine
cap model. No model is changed and no search is started here. The actual cap,
inlet stream and full 228-edge closure stay unchanged in the consumer.
-/
namespace NeutralNineCap.RootThirdEncoding

set_option Elab.async false

/-- Least-significant bit first; all five bits are retained. -/
def value5 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  b0.toNat + 2*b1.toNat + 4*b2.toNat + 8*b3.toNat + 16*b4.toNat

/-- Exactly five clauses, with no auxiliary variables. -/
def clauses (b0 b1 b2 b3 b4 : Bool) : List Bool :=
  [!b4, b3 || b0, !b3 || !b0,
   b3 || !b2 || !b1, !b3 || b2 || b1]

def accepted (b0 b1 b2 b3 b4 : Bool) : Bool :=
  (clauses b0 b1 b2 b3 b4).all id

/-- Exact Boolean identity; no cap-state or trajectory table is rerun. -/
theorem accepted_iff_alphabet (b0 b1 b2 b3 b4 : Bool) :
    accepted b0 b1 b2 b3 b4 = true ↔
      value5 b0 b1 b2 b3 b4 ∈ [1,3,5,10,12,14] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- The physical theorem supplies both penultimate branches and terminal4.
Every bit remains bound to the actual third coefficient at the chosen lap. -/
theorem returning_lap_root_clauses (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (a x z : Nat)
    (hroot : Q (76*j.val)=P++[a,x,z])
    (b0 b1 b2 b3 b4 : Bool) (hvalue : value5 b0 b1 b2 b3 b4=a) :
    accepted b0 b1 b2 b3 b4 = true := by
  apply (accepted_iff_alphabet b0 b1 b2 b3 b4).2
  rw [hvalue]
  exact (returning_neutral_lap_root_tail_options C Q h j P a x z hroot).1

/-- A literal clause-list interface for a signed-variable encoder. -/
theorem returning_lap_root_each_clause (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (a x z : Nat)
    (hroot : Q (76*j.val)=P++[a,x,z])
    (b0 b1 b2 b3 b4 : Bool) (hvalue : value5 b0 b1 b2 b3 b4=a) :
    ∀ clause ∈ clauses b0 b1 b2 b3 b4, clause=true := by
  have hc := returning_lap_root_clauses C Q h j P a x z hroot
    b0 b1 b2 b3 b4 hvalue
  simpa only [accepted, List.all_eq_true] using hc

#print axioms accepted_iff_alphabet
#print axioms returning_lap_root_clauses
#print axioms returning_lap_root_each_clause
end NeutralNineCap.RootThirdEncoding
