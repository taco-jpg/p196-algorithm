import P196.FoldedDFAMonitor.Actual196Certificate
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.BooleanAssignment

/-!
Finite stored supports for the existing original-196 certificate interface.
The new checks visit every stored product row and every required canonical
edge/terminal, and every stored safety row with all allowed pair symbols and
all center slots. They do not enumerate all pairs in Fin N.

No support, total DFA, labeling, or successful check is supplied here.
A sampled search prefix is not a certificate. List membership is deliberately
simple; no runtime or scalability bound is asserted.
-/
namespace Agent104.DFASafety.SparseCertificate0001
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding
open Agent104.DFASafety.NativeEncodingCompleteness
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev ProductRow (N : Nat) := State × Fin N × Fin N
abbrev SafetyRow (N : Nat) := Fin N × MonitorState

def productBit {N : Nat} (rows : List (ProductRow N))
    (s : State) (a b : Fin N) : Bool :=
  decide ((s, a, b) ∈ rows)

def safetyBit {N : Nat} (rows : List (SafetyRow N))
    (a : Fin N) (m : MonitorState) : Bool :=
  decide ((a, m) ∈ rows)

/-- Both starts, every outgoing canonical edge, and every terminal implication
are checked. The input/output DFA states remain independent. The optional
extra pair is read exactly once on the output side; centers are not pairs. -/
def checkSparseHorn {N : Nat} (M : DFA N)
    (rows : List (ProductRow N)) : Bool :=
  ((([0, 1] : List Nat).all
      (fun h => decide ((initial h, M.start, M.start) ∈ rows))) &&
    rows.all (fun row => Table.edges.all (fun e =>
      if e.source = row.1 then
        decide ((e.target, M.step row.2.1 e.input,
          M.step row.2.2 e.output) ∈ rows)
      else true))) &&
    rows.all (fun row => Table.terminals.all (fun r =>
      if r.source = row.1 then
        boolImplies (M.final row.2.1 r.center)
          (M.final (M.run row.2.2 r.extra.toList) r.outputCenter)
      else true))

/-- Sparse membership supplies the existing complete Horn checker, without
evaluating that checker's universal Fin N pair enumeration. -/
theorem sparse_horn_to_checkHorn {N : Nat} (M : DFA N)
    (rows : List (ProductRow N)) (hcheck : checkSparseHorn M rows = true) :
    checkHorn M (productBit rows) = true := by
  simp only [checkSparseHorn, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hstarts, hedges⟩, hterminals⟩
  apply (checkHorn_iff M (productBit rows)).2
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    have hmem : h ∈ ([0, 1] : List Nat) := by
      simp only [List.mem_cons, List.mem_singleton]
      omega
    change decide ((initial h, M.start, M.start) ∈ rows) = true
    exact List.all_eq_true.mp hstarts h hmem
  · intro e he a b hrow
    change decide ((e.source, a, b) ∈ rows) = true at hrow
    have hmem : (e.source, a, b) ∈ rows := of_decide_eq_true hrow
    have hlocal := List.all_eq_true.mp
      (List.all_eq_true.mp hedges (e.source, a, b) hmem) e he
    change decide ((e.target, M.step a e.input, M.step b e.output) ∈ rows) = true
    simpa only [if_pos rfl] using hlocal
  · intro r hr a b hrow ha
    change decide ((r.source, a, b) ∈ rows) = true at hrow
    have hmem : (r.source, a, b) ∈ rows := of_decide_eq_true hrow
    have hlocal := List.all_eq_true.mp
      (List.all_eq_true.mp hterminals (r.source, a, b) hmem) r hr
    have himp : boolImplies (M.final a r.center)
        (M.final (M.run b r.extra.toList) r.outputCenter) = true := by
      simpa only [if_pos rfl] using hlocal
    exact (boolImplies_iff _ _).mp himp ha

/-- The safety support contains the initial product, is closed under every
allowed symbol, and rejects every applicable bad center in the original
monitor. The empty-pair and None/Some 0 conventions are inherited unchanged. -/
def checkSparseSafety {N : Nat} (M : DFA N)
    (rows : List (SafetyRow N)) : Bool :=
  (decide ((M.start, MonitorState.m0) ∈ rows) &&
    rows.all (fun row => pairSymbols.all (fun q =>
      if pairAllowed (row.2 == .m0) q.val then
        decide ((M.step row.1 q.val, monitorStep row.2 q.val) ∈ rows)
      else true))) &&
    rows.all (fun row => centerSymbols.all (fun c =>
      boolImplies (badTerminal row.2 c) (!(M.final row.1 c))))

/-- Existing one-hot semantics identify the successor used by each complete
safety row. No sampled or universal opposite-parity negative lift is used. -/
theorem sparse_safety_to_checkSafetyRows {N : Nat} (B : BooleanDFA N)
    (hone : B.OneHot) (rows : List (SafetyRow N))
    (hcheck : checkSparseSafety B.toDFA rows = true) :
    checkSafetyRows B (safetyBit rows) = true := by
  simp only [checkSparseSafety, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hstart, htransitions⟩, hterminals⟩
  unfold checkSafetyRows
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · change decide ((B.zero, MonitorState.m0) ∈ rows) = true
    exact hstart
  · apply List.all_eq_true.mpr
    intro a _
    apply List.all_eq_true.mpr
    intro m _
    apply List.all_eq_true.mpr
    intro q hq
    split
    · rename_i hallowed
      apply List.all_eq_true.mpr
      intro b _
      apply (boolImplies_iff _ _).mpr
      intro hboth
      have hparts := Bool.and_eq_true_iff.mp hboth
      have hmem : (a, m) ∈ rows := of_decide_eq_true hparts.1
      have hlocal := List.all_eq_true.mp
        (List.all_eq_true.mp htransitions (a, m) hmem) q hq
      have hnext : decide
          ((B.toDFA.step a q.val, monitorStep m q.val) ∈ rows) = true := by
        simpa only [hallowed, if_true] using hlocal
      have hdest : B.toDFA.step a q.val = b :=
        (B.transition_iff hone a q b).1 hparts.2
      change decide ((b, monitorStep m q.val) ∈ rows) = true
      rw [← hdest]
      exact hnext
    · rfl
  · apply List.all_eq_true.mpr
    intro a _
    apply List.all_eq_true.mpr
    intro m _
    apply List.all_eq_true.mpr
    intro c hc
    apply (boolImplies_iff _ _).mpr
    intro hboth
    have hparts := Bool.and_eq_true_iff.mp hboth
    have hmem : (a, m) ∈ rows := of_decide_eq_true hparts.1
    have hlocal := List.all_eq_true.mp
      (List.all_eq_true.mp hterminals (a, m) hmem) c hc
    exact (boolImplies_iff _ _).mp hlocal hparts.2

/-- An explicit efficient view of the already-defined Boolean encoding.
This is only its existing alphabet totalization, not a new transition model.
Legal symbols and centers use the supplied total DFA exactly. -/
def alphabetDFA {N : Nat} (M : DFA N) : DFA N where
  positive := M.positive
  step a q := if q < 19 then M.step a q else a
  final a c := if CenterValid c then M.final a c else false

private theorem dfa_eq_of_fields {N : Nat} (M K : DFA N)
    (hs : M.step = K.step) (hf : M.final = K.final) : M = K := by
  cases M with
  | mk mp ms mf =>
    cases K with
    | mk kp ks kf =>
      change ms = ks at hs
      change mf = kf at hf
      cases hs
      cases hf
      rfl

/-- This removes any need to execute the Boolean encoding's dense successor
search when checking the sparse certificate for a supplied total machine. -/
theorem boolean_encoding_eq_alphabetDFA {N : Nat} (M : DFA N) :
    (booleanOfDFA M).toDFA = alphabetDFA M := by
  apply dfa_eq_of_fields
  · funext a q
    by_cases hq : q < 19
    · change (booleanOfDFA M).toDFA.step a q =
        (if q < 19 then M.step a q else a)
      simpa only [if_pos hq] using booleanOfDFA_step M a q hq
    · simp only [BooleanDFA.toDFA, alphabetDFA, dif_neg hq, if_neg hq]
  · funext a c
    by_cases hc : CenterValid c
    · change (booleanOfDFA M).toDFA.final a c =
        (if CenterValid c then M.final a c else false)
      simpa only [if_pos hc] using booleanOfDFA_final M a c hc
    · simp only [BooleanDFA.toDFA, alphabetDFA, dif_neg hc, if_neg hc]

/-- All certificate coverage obligations and the literal actual seed.
The state type includes every coordinate chosen by the supplied DFA; labels
may depend on the full refined state. Nothing supplies those labels here. -/
def checkSparseCertificate196 {N : Nat} (M : DFA N)
    (productRows : List (ProductRow N)) (safetyRows : List (SafetyRow N)) : Bool :=
  (checkSparseHorn (alphabetDFA M) productRows &&
    checkSparseSafety (alphabetDFA M) safetyRows) &&
    (alphabetDFA M).final ((alphabetDFA M).step (alphabetDFA M).start 7) (some 18)

/-- The sparse checks establish the original complete Boolean certificate.
One-hotness comes from the existing deterministic encoding theorem, not a
new enumeration of the whole state space. -/
theorem sparse_certificate_to_boolean {N : Nat} (M : DFA N)
    (productRows : List (ProductRow N)) (safetyRows : List (SafetyRow N))
    (hcheck : checkSparseCertificate196 M productRows safetyRows = true) :
    checkBooleanCertificate196 (booleanOfDFA M)
      (safetyBit safetyRows) (productBit productRows) = true := by
  simp only [checkSparseCertificate196, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨hhorn, hsparse⟩, hseed⟩
  have hencoding := boolean_encoding_eq_alphabetDFA M
  have hone : (booleanOfDFA M).OneHot := booleanOfDFA_oneHot M
  have hhorn' : checkHorn (booleanOfDFA M).toDFA (productBit productRows) = true := by
    rw [hencoding]
    exact sparse_horn_to_checkHorn (alphabetDFA M) productRows hhorn
  have hsparse' : checkSparseSafety (booleanOfDFA M).toDFA safetyRows = true := by
    rw [hencoding]
    exact hsparse
  have hsafety := sparse_safety_to_checkSafetyRows
    (booleanOfDFA M) hone safetyRows hsparse'
  have hseed' : checkActual196Seed (booleanOfDFA M) = true := by
    apply (checkActual196Seed_iff (booleanOfDFA M)).2
    rw [hencoding]
    exact hseed
  simp only [checkBooleanCertificate196, Bool.and_eq_true, and_assoc]
  exact ⟨(checkOneHot_iff (booleanOfDFA M)).2 hone, hsafety, hhorn', hseed'⟩

/-- Only the existing original-196 consumer is used for the final consequence.
No successful certificate, closed/safe labeling, or invariant exists by
virtue of this conditional theorem alone. -/
theorem sparse_certificate196_sound {N : Nat} (M : DFA N)
    (productRows : List (ProductRow N)) (safetyRows : List (SafetyRow N))
    (hcheck : checkSparseCertificate196 M productRows safetyRows = true) :
    Lychrel196.Decimal196Conjecture :=
  checkBooleanCertificate196_sound (booleanOfDFA M)
    (safetyBit safetyRows) (productBit productRows)
    (sparse_certificate_to_boolean M productRows safetyRows hcheck)

#print axioms sparse_horn_to_checkHorn
#print axioms sparse_safety_to_checkSafetyRows
#print axioms boolean_encoding_eq_alphabetDFA
#print axioms sparse_certificate_to_boolean
#print axioms sparse_certificate196_sound
end Agent104.DFASafety.SparseCertificate0001
