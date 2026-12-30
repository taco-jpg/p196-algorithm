from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
OUT = HERE.parent / 'lean/P196/FoldedDFAMonitor/CurrentMaskInstance.lean'


def read_dfa(path):
    tokens = [int(x) for x in path.read_text().split()]
    n = tokens[0]
    assert n > 0 and len(tokens) == 1 + 20 * n
    rows = [tokens[1 + 20*i:1 + 20*(i+1)] for i in range(n)]
    assert all(0 <= row[0] < 2048 for row in rows)
    assert all(0 <= x < n for row in rows for x in row[1:])
    return n, [r[0] for r in rows], [r[1:] for r in rows]


def nat_list(values):
    return '[' + ','.join(map(str, values)) + ']'


def machine(name, n, masks, rows):
    matrix = '[\n  ' + ',\n  '.join(nat_list(row) for row in rows) + '\n]'
    return f'''def {name}Rows : List (List Nat) := {matrix}

def {name}Masks : List Nat := {nat_list(masks)}

theorem {name}_shape :
    {name}Rows.length = {n} ∧ {name}Masks.length = {n} ∧
      {name}Rows.all (fun row => decide (row.length = 19)) = true ∧
      {name}Masks.all (fun mask => decide (mask < 2048)) = true := by
  decide +kernel

theorem {name}_all_bounds :
    {name}Rows.all (fun row => row.all (fun v => decide (v < {n}))) = true := by
  decide +kernel

theorem {name}_bounds (s : Fin {n}) (x : Fin 19) :
    (({name}Rows.getD s.val []).getD x.val 0) < {n} := by
  have hr := all_getD (fun row : List Nat => row.all (fun v => decide (v < {n})))
    {name}Rows {name}_all_bounds s.val [] (by decide)
  have hv := all_getD (fun v => decide (v < {n})) _ hr x.val 0 (by decide)
  exact of_decide_eq_true hv

def {name} : DFA {n} where
  positive := by decide
  step s x := if hx : x < 19 then
    ⟨({name}Rows.getD s.val []).getD x 0, {name}_bounds s ⟨x,hx⟩⟩
    else ⟨0, by decide⟩
  final s c := if CenterValid c then
    (({name}Masks.getD s.val 0 / 2 ^ centerCode c) % 2 == 1)
    else false

'''


n, masks, rows = read_dfa(HERE / 'original.dfa')
k, qmasks, qrows = read_dfa(HERE / 'quotient.dfa')
projection = [int(x) for x in (HERE / 'projection.txt').read_text().split()]
assert projection[0] == n and len(projection) == n + 1
projection = projection[1:]
assert projection[0] == 0 and all(0 <= x < k for x in projection)
assert all(masks[s] == qmasks[projection[s]] for s in range(n))
assert all(projection[rows[s][x]] == qrows[projection[s]][x]
           for s in range(n) for x in range(19))

text = '''import P196.FoldedDFAMonitor.CurrentMaskQuotient

/-!
Literal current-mask projection from research candidate round000.initial.dfa.
Every transition, terminal mask, and projected state is stored below. The
kernel checks the finite bounds, complete row dimensions, and full projection
predicate independently of the external partition producer and file parser.
Out-of-alphabet Nat symbols are explicitly sent to state zero. No modulo
reduction of exported transition values is used to manufacture a Fin bound.

This candidate's current mask has an actual closure counterexample. The result
demonstrates preservation of that counterexample by the exported quotient;
it does not claim the existence of a passing decimal-196 certificate.
-/
namespace Fusion196.CurrentMaskInstance
open FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety.FinitePrefixCertificate
open CurrentMaskQuotient
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem all_getD {A : Type} (p : A → Bool) (xs : List A)
    (h : xs.all p = true) (i : Nat) (fallback : A) (hf : p fallback = true) :
    p (xs.getD i fallback) = true := by
  induction xs generalizing i with
  | nil => simpa using hf
  | cons a xs ih =>
    have hp := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => exact hp.1
    | succ i => exact ih hp.2 i

'''
text += machine('original', n, masks, rows)
text += machine('quotient', k, qmasks, qrows)
text += f'''def projectionValues : List Nat := {nat_list(projection)}

theorem projection_shape : projectionValues.length = {n} := by decide +kernel

theorem projection_all_bounds : projectionValues.all (fun v => decide (v < {k})) = true := by
  decide +kernel

theorem projection_bounds (s : Fin {n}) : projectionValues.getD s.val 0 < {k} := by
  exact of_decide_eq_true (all_getD (fun v => decide (v < {k}))
    projectionValues projection_all_bounds s.val 0 (by decide))

def project (s : Fin {n}) : Fin {k} :=
  ⟨projectionValues.getD s.val 0, projection_bounds s⟩

theorem current_projection_checked : checkProjection original quotient project = true := by
  decide +kernel

theorem every_encoded_word (xs : List (Fin 19)) (c : Fin 11) :
    original.accepts ⟨xs.map Fin.val,
      Agent104.DFASafety.NativeEncodingCompleteness.decodeCenter c⟩ ↔
    quotient.accepts ⟨xs.map Fin.val,
      Agent104.DFASafety.NativeEncodingCompleteness.decodeCenter c⟩ :=
  encoded_accepts_iff original quotient project current_projection_checked xs c

def inputWord : Word := ⟨[1,1], some 6⟩
def outputWord : Word := ⟨[2,2], some 12⟩

theorem input_ready : Ready inputWord := by decide +kernel
theorem exact_successor : stepWord inputWord = outputWord := by decide +kernel

theorem original_witness : original.accepts inputWord ∧ ¬ original.accepts outputWord := by
  unfold DFA.accepts
  decide +kernel

/-- The literal all-width physical counterexample after projection. -/
theorem quotient_actual_counterexample :
    quotient.accepts (foldPrefix (width inputWord) (columns inputWord)) ∧
      ¬ quotient.accepts (foldPrefix
        (nextWidth (columns inputWord) (width inputWord))
        (nextColumns (columns inputWord) (width inputWord))) := by
  have hsource :
      original.accepts (foldPrefix (width inputWord) (columns inputWord)) ∧
        ¬ original.accepts (foldPrefix
          (nextWidth (columns inputWord) (width inputWord))
          (nextColumns (columns inputWord) (width inputWord))) := by
    change original.accepts (foldPrefix (width inputWord) (columns inputWord)) ∧
      ¬ original.accepts (stepWord inputWord)
    rw [ready_fold input_ready, exact_successor]
    exact original_witness
  exact (closure_counterexample_iff original quotient project current_projection_checked
    (width inputWord) (columns inputWord) (ready_admissible input_ready)).mp hsource

theorem quotient_literal_witness : quotient.accepts inputWord ∧ ¬ quotient.accepts outputWord := by
  have h := quotient_actual_counterexample
  change quotient.accepts (foldPrefix (width inputWord) (columns inputWord)) ∧
    ¬ quotient.accepts (stepWord inputWord) at h
  rwa [ready_fold input_ready, exact_successor] at h

#print axioms original_shape
#print axioms original_bounds
#print axioms quotient_shape
#print axioms quotient_bounds
#print axioms projection_shape
#print axioms projection_bounds
#print axioms current_projection_checked
#print axioms every_encoded_word
#print axioms input_ready
#print axioms exact_successor
#print axioms original_witness
#print axioms quotient_actual_counterexample
#print axioms quotient_literal_witness
end Fusion196.CurrentMaskInstance
'''
boundary = text.index('theorem current_projection_checked')
data = text[:boundary]
data += '''#print axioms original_shape
#print axioms original_all_bounds
#print axioms original_bounds
#print axioms quotient_shape
#print axioms quotient_all_bounds
#print axioms quotient_bounds
#print axioms projection_shape
#print axioms projection_all_bounds
#print axioms projection_bounds
end Fusion196.CurrentMaskInstance
'''
data_path = OUT.with_name('CurrentMaskInstanceData.lean')
data_path.write_text(data)

head = '''import P196.FoldedDFAMonitor.CurrentMaskInstanceData

/-! Row-wise kernel verification of the complete supplied projection.
Each row is checked separately to bound kernel normalization memory. The
finite case eliminator covers every original state exactly once. -/
namespace Fusion196.CurrentMaskInstance
open FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety.FinitePrefixCertificate
open Agent104.DFASafety.NativeEncodingCompleteness
open CurrentMaskQuotient
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

'''
head += f'''private def RowCheck (s : Fin {n}) : Prop :=
  (∀ x : Fin 19, project (original.step s x.val) = quotient.step (project s) x.val) ∧
    (∀ c : Fin 11, original.final s (decodeCenter c) =
      quotient.final (project s) (decodeCenter c))

'''
for i in range(n):
    head += f'''private theorem row_{i:03d} : RowCheck ⟨{i}, by decide⟩ := by
  unfold RowCheck
  decide +kernel

'''
cases = '(fun s => Fin.elim0 s)'
for i in reversed(range(n)):
    cases = f'Fin.cases row_{i:03d} ({cases})'
head += f'private theorem all_rows : ∀ s : Fin {n}, RowCheck s :=\n  {cases}\n\n'
tail = text[boundary:]
tail = tail.replace('''theorem current_projection_checked : checkProjection original quotient project = true := by
  decide +kernel''', '''theorem current_projection_checked : checkProjection original quotient project = true := by
  apply (checkProjection_iff original quotient project).mpr
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · intro s x
    exact (all_rows s).1 x
  · intro s c
    exact (all_rows s).2 c''')
OUT.write_text(head + tail)
manifest = {
    'original_states': n,
    'quotient_states': k,
    'transition_entries_checked': n*19,
    'terminal_slots_checked': n*11,
    'source_path': str(OUT),
    'source_sha256': hashlib.sha256(OUT.read_bytes()).hexdigest(),
    'source_bytes': OUT.stat().st_size,
    'data_source_path': str(data_path),
    'data_source_sha256': hashlib.sha256(data_path.read_bytes()).hexdigest(),
    'data_source_bytes': data_path.stat().st_size,
    'input_files': {f: {'sha256': hashlib.sha256((HERE/f).read_bytes()).hexdigest(),
                        'bytes': (HERE/f).stat().st_size}
                    for f in ['original.dfa','quotient.dfa','projection.txt']},
    'scope': 'Literal data extraction with independent exact finite projection comparison. Lean compilation remains a separate gate.'
}
(HERE/'generation-receipt.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps(manifest,indent=2))
