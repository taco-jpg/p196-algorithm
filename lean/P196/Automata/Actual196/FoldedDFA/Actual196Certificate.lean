import P196.Automata.Actual196.FoldedDFA.SafetyRows
import P196.Automata.BooleanCertificates.HornClosure.DFAArithmetic

/-! Conditional actual-196 soundness for the original Boolean DFA checks.
A certificate must pass one-hot, safety, full folded-Horn closure, and the
literal ACTUAL196 seed check. No satisfying DFA or certificate is provided.
All transducer and checker definitions are the existing canonical ones. -/
namespace Agent104.DFASafety
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The actual 196 folded seed is one pair 6+1=7 and center 9+9=18. -/
def checkActual196Seed {N : Nat} (B : BooleanDFA N) : Bool :=
  B.toDFA.final (B.toDFA.step B.zero 7) (some 18)

theorem checkActual196Seed_iff {N : Nat} (B : BooleanDFA N) :
    checkActual196Seed B = true ↔
      B.toDFA.accepts ⟨[7], some 18⟩ := Iff.rfl

/-- In the original eleven-center Boolean alphabet, some18 is slot10.
The none slot and the some0 slot remain distinct. -/
theorem checkActual196Seed_eq_slot10 {N : Nat} (B : BooleanDFA N) :
    checkActual196Seed B =
      B.f (B.toDFA.step B.zero 7) ⟨10, by decide⟩ := by
  exact B.toDFA_final_valid (B.toDFA.step B.zero 7) (some 18) (by decide)

private def actual196Columns (i : Nat) : Nat :=
  if i = 1 then 18 else 7

private theorem actual196Columns_admissible : Admissible 3 actual196Columns := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  · intro i hi hc
    have hm : i = 1 := by omega
    subst i
    decide

private theorem actual196Columns_fold :
    foldPrefix 3 actual196Columns = ⟨[7], some 18⟩ := by
  decide +kernel

private theorem actual196Columns_value :
    value actual196Columns 3 = Lychrel196.step 196 := by
  decide +kernel

/-- The actual-196 conclusion from the existing finite checker hypotheses.
The seed obligation is literal [7], some18, rather than unspecified
nonemptiness or acceptance of a different candidate integer. -/
theorem decimal196_of_boolean_certificate {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool)
    (rb : State → Fin N → Fin N → Bool)
    (hone : B.OneHot)
    (hsafety : checkSafetyRows B raw = true)
    (hhorn : checkHorn B.toDFA rb = true)
    (hseed : B.toDFA.accepts ⟨[7], some 18⟩) :
    Lychrel196.Decimal196Conjecture := by
  let A : Nat → (Nat → Nat) → Prop :=
    fun L q => Admissible L q ∧ B.toDFA.accepts (foldPrefix L q)
  have hcert : Horn B.toDFA (fun s a b => rb s a b = true) :=
    (checkHorn_iff B.toDFA rb).mp hhorn
  have hclosed : ∀ L q, A L q →
      A (nextWidth q L) (nextColumns q L) := by
    intro L q h
    exact ⟨NormalizationBridge.admissible_next q L h.1,
      horn_next_closed B.toDFA (fun s a b => rb s a b = true)
        hcert L q h.1 h.2⟩
  have hsafe : ∀ L q, A L q → ¬ BadWord L q := by
    intro L q h
    exact safety_rows_sound B raw hsafety hone L q h.1 h.2
  have hstart : A 3 actual196Columns := by
    refine ⟨actual196Columns_admissible, ?_⟩
    rw [actual196Columns_fold]
    exact hseed
  have htail : Lychrel196.IsLychrel (Lychrel196.step 196) := by
    have h := symbolic_language_seed_sound A hclosed hsafe 3
      actual196Columns actual196Columns_admissible hstart
    rwa [actual196Columns_value] at h
  change Lychrel196.IsLychrel 196
  intro k
  cases k with
  | zero => decide +kernel
  | succ k =>
      simpa only [Lychrel196.orbit_from_step] using htail k

/-- One finite Boolean check covering every explicit certificate obligation.
The existence of an input making this check true remains unresolved. -/
def checkBooleanCertificate196 {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool)
    (rb : State → Fin N → Fin N → Bool) : Bool :=
  checkOneHot B && checkSafetyRows B raw &&
    checkHorn B.toDFA rb && checkActual196Seed B

theorem checkBooleanCertificate196_sound {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool)
    (rb : State → Fin N → Fin N → Bool)
    (hcheck : checkBooleanCertificate196 B raw rb = true) :
    Lychrel196.Decimal196Conjecture := by
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc] at hcheck
  rcases hcheck with ⟨hone, hsafety, hhorn, hseed⟩
  exact decimal196_of_boolean_certificate B raw rb
    ((checkOneHot_iff B).mp hone) hsafety hhorn
    ((checkActual196Seed_iff B).mp hseed)

#print axioms checkActual196Seed_iff
#print axioms checkActual196Seed_eq_slot10
#print axioms decimal196_of_boolean_certificate
#print axioms checkBooleanCertificate196_sound
end Agent104.DFASafety
