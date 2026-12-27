import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause
import P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseSemantics

/-! Signed numeric correspondence for the existing incoming-profile factoring.
UNCOMPILED source. The ten shapes are the eight original quotient rows and
the two reverse-collector rows. Singleton groups and singleton routes reuse
their original Rc and Z keys. No new ID, emitter, query or witness is chosen.
The finite actual key-to-ID interpretation remains an explicit premise; this
file does not assert complete current-CNF correspondence or native enablement. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.FactoredCorrespondence
open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- Keep concrete finite-table implementations symbolic before the first
definition. The quotient rep abbreviation stays reducible to its accepted
underlying rep; only that implementation and the four table definitions are
opaque locally. Imported membership theorems provide every required fact. -/
attribute [local irreducible]
  IncomingProfile.Table.rep
  IncomingProfile.Quotient.Table.sourceGroups
  IncomingProfile.Quotient.Table.applications
  IncomingProfile.Quotient.Table.targetInputPairs
  IncomingProfile.Quotient.Table.targetApplications

/- Lean 4.19 normally captures command stderr into message storage. Disable
only that diagnostic capture, then flush each fixed marker through the existing
stderr stream. No file is opened, no profiler is enabled, and no theorem is
evaluated by this command. The literal call sites bound the output to1062 bytes. -/
set_option stderrAsMessages false
elab "factored_decl_progress " label:str : command => do
  Lean.Elab.Command.liftIO do
    let stream ← IO.getStderr
    stream.putStrLn ("P196_FACTORED_DECL " ++ label.getString)
    stream.flush

/-- A pure selector is elaborated before any hypothesis dependent on entries.
Its match therefore has no singleton-proof argument. Only this abstract list
is inspected; the caller's concrete profile table remains symbolic. -/
private def singleton_pair_alias {α β γ : Type}
    (fallback : γ) (pick : α → β → γ) : List (α × β) → γ
  | [(x, y)] => pick x y
  | _ => fallback

/-- Eliminate only an abstract list. This opaque theorem leaves the concrete
profile table outside the case split and receives the singleton meaning as
an explicit argument. It computes no table and introduces no new assumption
at the public endpoint. -/
private theorem singleton_pair_alias_meaning {α β γ : Type}
    (meaning : γ → Prop) (fallback : γ) (pick : α → β → γ)
    (entries : List (α × β))
    (single : ∀ x y, entries = [(x, y)] →
      (meaning (pick x y) ↔ meaning fallback)) :
    meaning (singleton_pair_alias fallback pick entries) ↔ meaning fallback := by
  cases entries with
  | nil => exact Iff.rfl
  | cons entry rest =>
      cases rest with
      | nil =>
          cases entry with
          | mk x y => exact single x y rfl
      | cons next rest => exact Iff.rfl

factored_decl_progress "00_before_Key"

/-- Coordinates follow the existing Python keys. Rc indices in the emitted
rows are canonical; source and target native tuples are a separate, pinned
boundary translation. No interpretation of an unreferenced key is required. -/
inductive Key (N : Nat) where
  | rc (index : Nat) (a b : Fin N)
  | d (a : Fin N) (letter : Nat) (successor : Fin N)
  | e (a : Fin N) (slot : Nat)
  | group (sources : List Nat) (a b : Fin N)
  | z (sources : List Nat) (out : Nat) (a successor : Fin N)
  | route (target letter : Nat) (a successor : Fin N)
  | last (out slot : Nat) (b : Fin N)
  deriving DecidableEq

factored_decl_progress "01_before_lookupKey"

/-- Exact alias selection used before lookup; it never allocates a singleton
SuGroup or SuY key. Other key families are unchanged. -/
def lookupKey {N : Nat} : Key N → Key N
  | .group sources a b =>
      match sources with
      | [i] => .rc i a b
      | _ => .group sources a b
  | .route target letter a b =>
      singleton_pair_alias (Key.route target letter a b)
        (fun sources out => Key.z sources out a b)
        (IncomingProfile.Quotient.Table.targetApplications (target, letter))
  | key => key

/-- The route branch uses the abstract selector directly. This definitional
alias requires no elimination or generalization of the concrete profile table;
the selector's singleton meaning is proved once on an abstract list above. -/
private theorem lookupKey_route_alias {N : Nat}
    (target letter : Nat) (a b : Fin N) :
    lookupKey (Key.route target letter a b) =
      singleton_pair_alias (Key.route target letter a b)
        (fun sources out => Key.z sources out a b)
        (IncomingProfile.Quotient.Table.targetApplications (target, letter)) := by
  rfl

factored_decl_progress "02_before_Meaning"

def Meaning {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) : Key N → Prop
  | .rc i a b => rc i a b
  | .d a letter successor => M.step a letter = successor
  | .e a slot => M.final a (slotCenter slot) = true
  | .group sources a b => SourceUnion.groupFromRc rc sources a b
  | .z sources out a successor => z sources out a successor
  | .route target letter a successor =>
      IncomingProfile.Quotient.routesFromZ IncomingProfile.Quotient.Table.rep
        z target letter a successor
  | .last out slot b => last out slot b

factored_decl_progress "03_before_lookup_key_meaning"

/-- The exact canonical collector definitions justify both ID aliases.
This theorem does not require choosing another Rc or output witness. -/
theorem lookup_key_meaning {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) (key : Key N) :
    Meaning M rc z last (lookupKey key) ↔ Meaning M rc z last key := by
  cases key with
  | group sources a b =>
      cases sources with
      | nil => exact Iff.rfl
      | cons i rest =>
          cases rest with
          | nil =>
              change rc i a b ↔ SourceUnion.groupFromRc rc [i] a b
              exact (SourceUnion.Table.group_singleton_eq rc [i] i a b rfl).symm
          | cons j rest => exact Iff.rfl
  | route target letter a b =>
      rw [lookupKey_route_alias]
      exact singleton_pair_alias_meaning
        (Meaning M rc z last) (Key.route target letter a b)
        (fun sources out => Key.z sources out a b)
        (IncomingProfile.Quotient.Table.targetApplications (target, letter))
        (fun sources out h =>
          (IncomingProfile.Quotient.Table.route_singleton_eq
            z target letter out sources h a b).symm)
  | rc i a b => exact Iff.rfl
  | d a letter successor => exact Iff.rfl
  | e a slot => exact Iff.rfl
  | z sources out a successor => exact Iff.rfl
  | last out slot b => exact Iff.rfl

factored_decl_progress "04_before_nativeKey"

/-- Existing Rc/d identities are reused without allocation or renumbering. -/
def nativeKey {N : Nat} : NativeKey N → Key N
  | .rc index a b => .rc index.val.val a b
  | .d a letter successor => .d a letter.val successor

factored_decl_progress "05_before_AgreesWithExisting"

def AgreesWithExisting {N : Nat} (ids : Key N → Nat) (base : ExistingIds N) : Prop :=
  ∀ key, ids (nativeKey key) = base.value key

factored_decl_progress "06_before_existing_numeric_keys_bound"

/-- The already established Numeric interpretation supplies the Rc/d part
of this larger interface. Final and collector key interpretations are not
inferred from it, and remain separate same-assignment obligations. -/
theorem existing_numeric_keys_bound {N : Nat} (ids : Key N → Nat)
    (base : ExistingIds N) (assignment : Nat → Bool) (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (hagrees : AgreesWithExisting ids base)
    (hi : Interpretation base assignment (booleanOfDFA M) rc) (key : NativeKey N) :
    0 < ids (lookupKey (nativeKey key)) ∧
      (assignment (ids (lookupKey (nativeKey key))) = true ↔
        Meaning M rc z last (lookupKey (nativeKey key))) := by
  cases key with
  | rc index a b =>
      change 0 < ids (.rc index.val.val a b) ∧
        (assignment (ids (.rc index.val.val a b)) = true ↔ rc index.val.val a b)
      have hkey := hagrees (.rc index a b)
      change ids (Key.rc index.val.val a b) = base.value (NativeKey.rc index a b) at hkey
      rw [hkey]
      exact ⟨base.positive _, hi.rc_atom index a b⟩
  | d a letter successor =>
      change 0 < ids (.d a letter.val successor) ∧
        (assignment (ids (.d a letter.val successor)) = true ↔
          M.step a letter.val = successor)
      have hkey := hagrees (.d a letter successor)
      change ids (Key.d a letter.val successor) =
        base.value (NativeKey.d a letter successor) at hkey
      rw [hkey]
      refine ⟨base.positive _, ?_⟩
      rw [hi.transition_atom a letter successor]
      change decide (M.step a letter.val = successor) = true ↔
        M.step a letter.val = successor
      simp only [decide_eq_true_eq]

factored_decl_progress "07_before_signedLiteral"

def signedLiteral {N : Nat} (ids : Key N → Nat) (literal : Key N × Bool) : Int :=
  if literal.2 then Int.ofNat (ids (lookupKey literal.1))
  else negativeId (ids (lookupKey literal.1))

factored_decl_progress "08_before_signedClause"

def signedClause {N : Nat} (ids : Key N → Nat)
    (clause : List (Key N × Bool)) : List Int :=
  clause.map (signedLiteral ids)

factored_decl_progress "09_before_InterpretsClause"

/-- Only the finite keys actually appearing in this clause are required.
The same numeric assignment interprets all of them, including aliases.
A successful Python domain preflight alone is not a proof of this premise. -/
def InterpretsClause {N : Nat} (ids : Key N → Nat) (assignment : Nat → Bool)
    (M : DFA N) (rc : Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) (clause : List (Key N × Bool)) : Prop :=
  ∀ literal ∈ clause,
    0 < ids (lookupKey literal.1) ∧
      (assignment (ids (lookupKey literal.1)) = true ↔
        Meaning M rc z last (lookupKey literal.1))

factored_decl_progress "10_before_negative_literal_iff"

private theorem negative_literal_iff (assignment : Nat → Bool)
    (id : Nat) (hp : 0 < id) :
    LiteralHolds assignment (negativeId id) ↔ assignment id = false := by
  cases id with
  | zero => exact False.elim (Nat.lt_irrefl 0 hp)
  | succ n => exact Iff.rfl

factored_decl_progress "11_before_bool_false_iff"

private theorem bool_false_iff (value : Bool) :
    value = false ↔ ¬ value = true := by
  cases value <;> simp

factored_decl_progress "12_before_interpreted_literal_iff"

private theorem interpreted_literal_iff {N : Nat} (ids : Key N → Nat)
    (assignment : Nat → Bool) (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) (literal : Key N × Bool)
    (hp : 0 < ids (lookupKey literal.1))
    (hi : assignment (ids (lookupKey literal.1)) = true ↔
      Meaning M rc z last (lookupKey literal.1)) :
    LiteralHolds assignment (signedLiteral ids literal) ↔
      NativeCNF.LiteralHolds (Meaning M rc z last) literal := by
  rcases literal with ⟨key, polarity⟩
  have hmeaning := hi.trans (lookup_key_meaning M rc z last key)
  cases polarity with
  | false =>
      change LiteralHolds assignment (negativeId (ids (lookupKey key))) ↔
        ¬ Meaning M rc z last key
      rw [negative_literal_iff assignment _ hp, bool_false_iff]
      exact not_congr hmeaning
  | true =>
      change (0 < ids (lookupKey key) ∧
        assignment (ids (lookupKey key)) = true) ↔ Meaning M rc z last key
      exact ⟨fun h => hmeaning.mp h.2, fun h => ⟨hp, hmeaning.mpr h⟩⟩

factored_decl_progress "13_before_signed_clause_iff"

/-- Integer signs and literal order agree with the typed source clauses.
The positive-ID condition rules out DIMACS zero. No injectivity assumption
is needed for this conditional satisfaction equivalence. -/
theorem signed_clause_iff {N : Nat} (ids : Key N → Nat)
    (assignment : Nat → Bool) (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop) (clause : List (Key N × Bool))
    (hi : InterpretsClause ids assignment M rc z last clause) :
    ClauseHolds assignment (signedClause ids clause) ↔
      NativeCNF.ClauseHolds (Meaning M rc z last) clause := by
  constructor
  · rintro ⟨value, hm, hv⟩
    obtain ⟨literal, hl, he⟩ := List.mem_map.mp hm
    rw [← he] at hv
    exact ⟨literal, hl,
      (interpreted_literal_iff ids assignment M rc z last literal
        (hi literal hl).1 (hi literal hl).2).mp hv⟩
  · rintro ⟨literal, hl, hv⟩
    exact ⟨signedLiteral ids literal, List.mem_map.mpr ⟨literal, hl, rfl⟩,
      (interpreted_literal_iff ids assignment M rc z last literal
        (hi literal hl).1 (hi literal hl).2).mpr hv⟩

factored_decl_progress "14_before_Row"

/-- Fixed descriptors for the eight live incoming-profile clause families and
the two existing reverse families. Finite table membership is checked below;
Nat native indices, output letters and slots are never silently reinterpreted. -/
inductive Row (N : Nat) where
  | initial
  | collect (sources : List Nat) (i : Nat) (a b : Fin N)
  | output (sources : List Nat) (out : Nat) (a b successor : Fin N)
  | route (target letter : Nat) (sources : List Nat) (out : Nat) (a b : Fin N)
  | input (target letter : Nat) (a successor b : Fin N)
  | short (i slot : Nat) (finish : FinishRow) (a b : Fin N)
  | long (i slot : Nat) (finish : FinishRow) (out : Nat) (a b : Fin N)
  | lastOutput (out slot : Nat) (b successor : Fin N)
  | groupReverse (sources : List Nat) (a b : Fin N)
  | routeReverse (target letter : Nat) (a b : Fin N)

factored_decl_progress "15_before_Row_valid"

def Row.valid {N : Nat} : Row N → Prop
  | .initial => True
  | .collect sources i _ _ =>
      sources ∈ IncomingProfile.Quotient.Table.sourceGroups ∧
        sources.length ≠ 1 ∧ i ∈ sources
  | .output sources out _ _ _ =>
      (sources, out) ∈ IncomingProfile.Quotient.Table.applications
  | .route target letter sources out _ _ =>
      (sources, out) ∈
          IncomingProfile.Quotient.Table.targetApplications (target, letter) ∧
        (IncomingProfile.Quotient.Table.targetApplications (target, letter)).length ≠ 1
  | .input target letter _ _ _ =>
      (target, letter) ∈ IncomingProfile.Quotient.Table.targetInputPairs
  | .short i slot finish _ _ =>
      i < 45 ∧ slot < 11 ∧ finish ∈ finishRows i slot ∧ finish.extra = none
  | .long i slot finish out _ _ =>
      i < 45 ∧ slot < 11 ∧ finish ∈ finishRows i slot ∧ finish.extra = some out
  | .lastOutput out slot _ _ => NativeVendor.Factored.LongTarget out slot
  | .groupReverse sources _ _ =>
      sources ∈ IncomingProfile.Quotient.Table.sourceGroups ∧ sources.length ≠ 1
  | .routeReverse target letter _ _ =>
      (target, letter) ∈ IncomingProfile.Quotient.Table.targetInputPairs ∧
        (IncomingProfile.Quotient.Table.targetApplications (target, letter)).length ≠ 1

factored_decl_progress "16_before_Row_clause"

/-- Exact emitted signs and coordinates. All original 45 finish sources are
retained; only Rc keys use their accepted representative. -/
def Row.clause {N : Nat} (M : DFA N) : Row N → List (Key N × Bool)
  | .initial => [(.rc (IncomingProfile.Quotient.Table.rep 0) M.start M.start, true)]
  | .collect sources i a b => [(.rc i a b, false), (.group sources a b, true)]
  | .output sources out a b successor =>
      [(.group sources a b, false), (.d b out successor, false),
        (.z sources out a successor, true)]
  | .route target letter sources out a b =>
      [(.z sources out a b, false), (.route target letter a b, true)]
  | .input target letter a successor b =>
      [(.route target letter a b, false), (.d a letter successor, false),
        (.rc target successor b, true)]
  | .short i slot finish a b =>
      [(.rc (IncomingProfile.Quotient.Table.rep i) a b, false),
        (.e a slot, false), (.e b finish.slot, true)]
  | .long i slot finish out a b =>
      [(.rc (IncomingProfile.Quotient.Table.rep i) a b, false),
        (.e a slot, false), (.last out finish.slot b, true)]
  | .lastOutput out slot b successor =>
      [(.last out slot b, false), (.d b out successor, false),
        (.e successor slot, true)]
  | .groupReverse sources a b =>
      (.group sources a b, false) :: sources.map (fun i => (.rc i a b, true))
  | .routeReverse target letter a b =>
      (.route target letter a b, false) ::
        (IncomingProfile.Quotient.Table.targetApplications (target, letter)).map
          (fun application => (.z application.1 application.2 a b, true))

factored_decl_progress "17_before_implication_clause"

private theorem implication_clause {α : Type} (P : α → Prop) (a b : α)
    (h : P a → P b) : NativeCNF.ClauseHolds P [(a, false), (b, true)] := by
  classical
  by_cases ha : P a
  · exact ⟨(b, true), by simp, h ha⟩
  · exact ⟨(a, false), by simp, ha⟩

factored_decl_progress "18_before_implication2_clause"

private theorem implication2_clause {α : Type} (P : α → Prop) (a b c : α)
    (h : P a → P b → P c) :
    NativeCNF.ClauseHolds P [(a, false), (b, false), (c, true)] := by
  classical
  by_cases ha : P a
  · by_cases hb : P b
    · exact ⟨(c, true), by simp, h ha hb⟩
    · exact ⟨(b, false), by simp, hb⟩
  · exact ⟨(a, false), by simp, ha⟩

factored_decl_progress "19_before_reverse_clause"

private theorem reverse_clause {α β : Type} (P : α → Prop)
    (antecedent : α) (items : List β) (atom : β → α)
    (h : P antecedent → ∃ item ∈ items, P (atom item)) :
    NativeCNF.ClauseHolds P
      ((antecedent, false) :: items.map (fun item => (atom item, true))) := by
  classical
  by_cases ha : P antecedent
  · obtain ⟨item, hm, hv⟩ := h ha
    exact ⟨(atom item, true),
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨item, hm, rfl⟩), hv⟩
  · exact ⟨(antecedent, false), by simp, ha⟩

factored_decl_progress "20_before_valid_row_holds"

private theorem valid_row_holds {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.Quotient.Rows M IncomingProfile.Quotient.Table.rep rc
      (SourceUnion.groupFromRc rc) z
      (IncomingProfile.Quotient.routesFromZ IncomingProfile.Quotient.Table.rep z) last)
    (row : Row N) (hv : row.valid) :
    NativeCNF.ClauseHolds (Meaning M rc z last) (row.clause M) := by
  cases row with
  | initial =>
      change NativeCNF.ClauseHolds (Meaning M rc z last)
        [(Key.rc (IncomingProfile.Quotient.Table.rep 0) M.start M.start, true)]
      exact ⟨(Key.rc (IncomingProfile.Quotient.Table.rep 0) M.start M.start, true),
        List.Mem.head [], hrows.initial⟩
  | collect sources i a b =>
      exact implication_clause (Meaning M rc z last)
        (Key.rc i a b) (Key.group sources a b)
        (hrows.collect_sources sources
          ((IncomingProfile.Quotient.Table.sourceGroups_mem_iff sources).mp hv.1)
          i hv.2.2 a b)
  | output sources out a b successor =>
      exact implication2_clause (Meaning M rc z last)
        (Key.group sources a b) (Key.d b out successor)
        (Key.z sources out a successor)
        (hrows.output sources out
          ((IncomingProfile.Quotient.Table.applications_mem_iff sources out).mp hv)
          a b successor)
  | route target letter sources out a b =>
      obtain ⟨ht, hs⟩ :=
        (IncomingProfile.Quotient.Table.targetApplications_mem_iff
          target letter out sources).mp hv.1
      exact implication_clause (Meaning M rc z last)
        (Key.z sources out a b) (Key.route target letter a b)
        (fun hz => hrows.route target letter out ht a b (hs ▸ hz))
  | input target letter a successor b =>
      exact implication2_clause (Meaning M rc z last)
        (Key.route target letter a b) (Key.d a letter successor)
        (Key.rc target successor b)
        (hrows.input target letter
          ((IncomingProfile.Quotient.Table.targetInputPairs_mem_iff target letter).mp hv)
          a successor b)
  | short i slot finish a b =>
      exact implication2_clause (Meaning M rc z last)
        (Key.rc (IncomingProfile.Quotient.Table.rep i) a b)
        (Key.e a slot) (Key.e b finish.slot)
        (hrows.short i hv.1 slot hv.2.1 finish hv.2.2.1 hv.2.2.2 a b)
  | long i slot finish out a b =>
      exact implication2_clause (Meaning M rc z last)
        (Key.rc (IncomingProfile.Quotient.Table.rep i) a b)
        (Key.e a slot) (Key.last out finish.slot b)
        (hrows.long i hv.1 slot hv.2.1 finish hv.2.2.1 out hv.2.2.2 a b)
  | lastOutput out slot b successor =>
      exact implication2_clause (Meaning M rc z last)
        (Key.last out slot b) (Key.d b out successor) (Key.e successor slot)
        (hrows.last_output out slot hv b successor)
  | groupReverse sources a b =>
      exact reverse_clause (Meaning M rc z last)
        (Key.group sources a b) sources (fun i => Key.rc i a b)
        (fun hg => hg)
  | routeReverse target letter a b =>
      exact reverse_clause (Meaning M rc z last)
        (Key.route target letter a b)
        (IncomingProfile.Quotient.Table.targetApplications (target, letter))
        (fun application => Key.z application.1 application.2 a b)
        (fun hy => (IncomingProfile.Quotient.Table.collectedRoute_iff
          z target letter a b).mpr hy)

factored_decl_progress "21_before_same_witness_factored_numeric_rows"

/-- One existing assignment and one unchanged semantic witness suffice for
every selected valid factored row. Exact finite descriptor coverage and the
real Python key-to-ID map remain obligations of the concrete encoder boundary.
Nothing here preserves arbitrary prior assignments to collector or Rc keys. -/
theorem same_witness_factored_numeric_rows {N : Nat}
    (M : DFA N) (rc : Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.Quotient.Rows M IncomingProfile.Quotient.Table.rep rc
      (SourceUnion.groupFromRc rc) z
      (IncomingProfile.Quotient.routesFromZ IncomingProfile.Quotient.Table.rep z) last)
    (ids : Key N → Nat) (assignment : Nat → Bool) (rows : List (Row N))
    (hvalid : ∀ row ∈ rows, row.valid)
    (hinterpretation : ∀ row ∈ rows,
      InterpretsClause ids assignment M rc z last (row.clause M)) :
    ∀ row ∈ rows, ClauseHolds assignment (signedClause ids (row.clause M)) := by
  intro row hm
  apply (signed_clause_iff ids assignment M rc z last (row.clause M)
    (hinterpretation row hm)).mpr
  exact valid_row_holds M rc z last hrows row (hvalid row hm)

factored_decl_progress "22_before_axiom_reports"

#print axioms lookup_key_meaning
#print axioms existing_numeric_keys_bound
#print axioms signed_clause_iff
#print axioms same_witness_factored_numeric_rows

factored_decl_progress "23_complete"

end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.FactoredCorrespondence
