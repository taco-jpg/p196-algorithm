import Std

namespace P196.OriginalCountObserver.FiniteCarrierMemoKey

universe u v w

variable {State : Type u} {Clause : Type v} {Index : Type w} {n : Nat}

/-- Both keys use the same complete, ordered carrier at the same remaining length. -/
def Supported (carrier : Fin n → State) (allowed : State → Prop) : Prop :=
  ∀ a, allowed a → ∃ i, carrier i = a

/-- Equality of all carrier membership bits preserves the complete allowed predicate.
No injectivity of the carrier is needed; the empty carrier is also covered. -/
theorem membership_code_exact (carrier : Fin n → State)
    (left right : State → Prop)
    (hLeft : Supported carrier left) (hRight : Supported carrier right) :
    (∀ i, left (carrier i) ↔ right (carrier i)) ↔
      ∀ a, left a ↔ right a :=
  Iff.intro
    (fun h a =>
      Iff.intro
        (fun ha =>
          Exists.elim (hLeft a ha) (fun i hi =>
            Eq.subst (motive := fun b => right b) hi
              ((h i).1 (Eq.subst (motive := fun b => left b) hi.symm ha))))
        (fun ha =>
          Exists.elim (hRight a ha) (fun i hi =>
            Eq.subst (motive := fun b => left b) hi
              ((h i).2 (Eq.subst (motive := fun b => right b) hi.symm ha)))))
    (fun h i => h (carrier i))

/-- The terminal predicate is exactly the allowed-subset test plus all positive hits
at one candidate mask. Only the allowed-set key is compressed. -/
theorem fibre_test_exact (carrier : Fin n → State)
    (left right : State → Prop) (hit : Clause → State → Prop)
    (hLeft : Supported carrier left) (hRight : Supported carrier right)
    (hCode : ∀ i, left (carrier i) ↔ right (carrier i)) (candidate : State → Prop) :
    ((∀ a, candidate a → left a) ∧ ∀ j, ∃ a, candidate a ∧ hit j a) ↔
      ((∀ a, candidate a → right a) ∧ ∀ j, ∃ a, candidate a ∧ hit j a) :=
  let h := (membership_code_exact carrier left right hLeft hRight).1 hCode
  Iff.intro
    (fun hs => And.intro (fun a ha => (h a).1 (hs.1 a ha)) hs.2)
    (fun hs => And.intro (fun a ha => (h a).2 (hs.1 a ha)) hs.2)

/-- Memo reuse retains every indexed word and the same full candidate masks.
The caller keeps the remaining length, center and all positive-clause data unchanged. -/
theorem candidate_language_exact (carrier : Fin n → State)
    (left right : State → Prop) (hit : Clause → State → Prop)
    (hLeft : Supported carrier left) (hRight : Supported carrier right)
    (hCode : ∀ i, left (carrier i) ↔ right (carrier i))
    (words : Index → List Nat) (masks : Index → State → Prop) (word : List Nat) :
    (∃ k, words k = word ∧
      ((∀ a, masks k a → left a) ∧ ∀ j, ∃ a, masks k a ∧ hit j a)) ↔
    (∃ k, words k = word ∧
      ((∀ a, masks k a → right a) ∧ ∀ j, ∃ a, masks k a ∧ hit j a)) :=
  Iff.intro
    (fun h =>
      Exists.elim h (fun k hk =>
        Exists.intro k (And.intro hk.1
          ((fibre_test_exact carrier left right hit hLeft hRight hCode (masks k)).1 hk.2))))
    (fun h =>
      Exists.elim h (fun k hk =>
        Exists.intro k (And.intro hk.1
          ((fibre_test_exact carrier left right hit hLeft hRight hCode (masks k)).2 hk.2))))

#print axioms membership_code_exact
#print axioms fibre_test_exact
#print axioms candidate_language_exact

end P196.OriginalCountObserver.FiniteCarrierMemoKey
