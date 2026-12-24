import P196.V3ProtectedFront.ReturnTiming

/-! Variable-duration chains of actual original-family returns.
Every edge retains its own strict before-contact hypothesis. The only
physical input is the verified ReturnTiming theorem; no new front,
finite-state, or ordinary-step certificate is introduced. -/
namespace V3ProtectedFront.ReturnChain
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.ReturnTiming
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Total ordinary time in the first n return segments. -/
def elapsed (duration : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed duration n+duration n

/-- Actual positive-time returns conserve elapsed time plus the remaining
outer budget. The index outerIndex i denotes actual outer reserve minus
one. Neutral/inner stocks and either original suffix may change at every
return; each edge must precede that source's own protected contact. -/
theorem finite_original_return_chain
    (neutral outerIndex inner duration : Nat → Nat)
    (suffix : Nat → Fin 2) (n : Nat)
    (hpositive : ∀ i, i<n → 0<duration i)
    (hcontact : ∀ i, i<n → duration i<88*(outerIndex i+1)+79)
    (hreturn : ∀ i, i<n →
      orbit 10
        (SourceCapture.originalValue (neutral i) (outerIndex i+1)
          (inner i) (suffix i)) (duration i)=
      SourceCapture.originalValue (neutral (i+1)) (outerIndex (i+1)+1)
        (inner (i+1)) (suffix (i+1))) :
    elapsed duration n+88*outerIndex n=88*outerIndex 0 ∧
      n≤outerIndex 0 := by
  have haux : ∀ m, m≤n →
      elapsed duration m+88*outerIndex m=88*outerIndex 0 ∧
        m+outerIndex m≤outerIndex 0 := by
    intro m
    induction m with
    | zero =>
        intro hm
        simp [elapsed]
    | succ m ih =>
        intro hm
        obtain ⟨hbudget,hcount⟩ := ih (by omega)
        have hmn : m<n := by omega
        have htime := original_return_time_before_contact
          (neutral m) (outerIndex m) (inner m)
          (neutral (m+1)) (outerIndex (m+1)) (inner (m+1))
          (duration m) (suffix m) (suffix (m+1))
          (hcontact m hmn) (hreturn m hmn)
        have hpos := hpositive m hmn
        constructor
        · simp only [elapsed]
          omega
        · omega
  obtain ⟨hbudget,hcount⟩ := haux n (by omega)
  exact ⟨hbudget,by omega⟩

/-- No infinite renewal chain can stay in these two original families
through positive-time returns before each successive source's contact.
A segment at or after contact is outside this obstruction. -/
theorem no_infinite_original_return_chain
    (neutral outerIndex inner duration : Nat → Nat)
    (suffix : Nat → Fin 2)
    (hpositive : ∀ i, 0<duration i)
    (hcontact : ∀ i, duration i<88*(outerIndex i+1)+79) :
    ¬ (∀ i,
      orbit 10
        (SourceCapture.originalValue (neutral i) (outerIndex i+1)
          (inner i) (suffix i)) (duration i)=
      SourceCapture.originalValue (neutral (i+1)) (outerIndex (i+1)+1)
        (inner (i+1)) (suffix (i+1))) := by
  intro hreturn
  have hchain := finite_original_return_chain
    neutral outerIndex inner duration suffix (outerIndex 0+1)
    (fun i _ => hpositive i) (fun i _ => hcontact i)
    (fun i _ => hreturn i)
  have hcount := hchain.2
  omega

#print axioms finite_original_return_chain
#print axioms no_infinite_original_return_chain
end V3ProtectedFront.ReturnChain
